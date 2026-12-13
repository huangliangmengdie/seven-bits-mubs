"""Run independent checks on a temporary copy and optionally check Lean."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROOF = ROOT / "Proof"
SCRIPTS = [
    "find_squares", "exact_certificate", "matching_identity", "exact_grid",
    "historical_check", "density_check", "recover_states", "continuous_check"
]


def hashes():
    entries = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for entry in entries:
        expected, filename = entry.split("  ", 1)
        p = (ROOT / filename).resolve()
        if not p.is_relative_to(ROOT) or sha256(p.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum mismatch: {filename}")
    print(f"SHA256: {len(entries)} files match the bundled manifest.", flush=True)


def python_checks():
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1")
    with tempfile.TemporaryDirectory() as td:
        path = Path(td)
        for name in SCRIPTS:
            copyfile(HERE / f"{name}.py", path / f"{name}.py")
        for name in SCRIPTS:
            print(f"\n--- {name}.py ---", flush=True)
            subprocess.run([sys.executable, f"{name}.py"], cwd=path, env=env, check=True)
        for name in ["states40.csv", "grid64.csv"]:
            with (HERE / name).open(encoding="utf-8", newline="") as a, \
                 (path / name).open(encoding="utf-8", newline="") as b:
                if list(csv.reader(a)) != list(csv.reader(b)):
                    raise ValueError(f"Regenerated data differ: {name}")
    print("Both regenerated CSV tables agree.", flush=True)


def lean_checks(replay):
    subprocess.run(["lake", "build"], cwd=PROOF, check=True)
    run = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=PROOF, check=True,
                         capture_output=True, encoding="utf-8")
    names = [s.split()[-1] for s in (PROOF / "Audit.lean").read_text(encoding="utf-8").splitlines()
             if s.startswith("#print axioms ")]
    expected = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
    if not names or run.stdout.splitlines() != expected:
        print(run.stdout, run.stderr)
        raise ValueError("Inspect the axiom audit above.")
    print(f"Checked axiom lists for {len(names)} declarations.", flush=True)
    subprocess.run(["lake", "env", "lean", "../Verification/Statements.lean"], cwd=PROOF, check=True)
    if replay:
        subprocess.run(["bash", "replay.sh"], cwd=PROOF, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Also build and audit the Lean project")
    parser.add_argument("--replay", action="store_true", help="Also build, audit and replay with leanchecker")
    args = parser.parse_args()
    hashes()
    python_checks()
    if args.lean or args.replay:
        lean_checks(args.replay)
    print("All requested checks passed.")
