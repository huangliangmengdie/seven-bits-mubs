"""Find all entropy-minimizing pure states for four or five MUBs in C^4.

Inputs are COLUMN basis vectors U[b, :, j]. This is a floating point tool
for using the exact theorem, not a proof or a guarantee for noisy data.

    python recover_states.py                         # self-test
    python recover_states.py bases.npy minima.npz     # user data

Example as a module:
    from recover_states import recover, REFERENCE
    result = recover(REFERENCE)
    print(result["states"][0], result["bits"][0])
"""
import argparse
import csv
import itertools
from functools import lru_cache
from pathlib import Path
import numpy as np
from exact_grid import F, V, edge_matrix

LABELS = "IFHJK"
REFERENCE = np.stack([np.eye(4), np.asarray(F, complex)] +
                     [np.asarray(edge_matrix(i, 0, 0), complex) for i in (2, 3, 4)])
VERTICES = np.asarray(V, complex)
TOL = 1e-9


def close(x, y, eps=TOL):
    return np.allclose(x, y, atol=eps, rtol=0)


def is_permutation(x):
    """True if this real square array is close to a permutation matrix."""
    chosen = np.argmax(x, axis=1)
    return len(set(chosen)) == len(x) and close(x, np.eye(len(x))[chosen], 8*TOL)


@lru_cache(None)
def catalogue(omitted):
    """Use exact labels from the supplied table, up to global phase."""
    states, ids = [], []
    scale = {"1": 1, "2": 2, "sqrt(2)": np.sqrt(2)}
    with Path(__file__).with_name("states40.csv").open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            if omitted and omitted not in row["uniform_bases"]:
                continue
            z = np.array([complex(row[j].replace('i', 'j')) for j in "ABCD"])
            states.append(VERTICES @ z / scale[row["divide_by"]])
            ids.append(row["id"])
    if len(states) != (16 if omitted else 40):
        raise ValueError("Check states40.csv or regenerate it with exact_grid.py.")
    return np.array(states), np.array(ids)


def align(u):
    """Return a single change of coordinates and the input-basis labels."""
    if u.shape not in ((4, 4, 4), (5, 4, 4)) or not np.isfinite(u).all():
        raise ValueError("Expected finite columns in a (4 or 5, 4, 4) array.")
    if np.max(np.abs(u)) > 1 + TOL:
        raise ValueError("Basis entries must have modulus at most one.")
    for i, a in enumerate(u):
        if not close(a.conj().T @ a, np.eye(4)):
            raise ValueError(f"Basis {i} is not orthonormal.")
        for j, b in enumerate(u[:i]):
            if not close(np.abs(a.conj().T @ b)**2, 0.25):
                raise ValueError(f"Bases {i} and {j} are not mutually unbiased.")

    # Fix the first basis and dephase the first column of the second.
    # In the presence of two further MUBs this makes the other columns
    # real sign patterns up to phase (Section 6 in the English note).
    first = u[0].conj().T
    d = first @ u[1, :, 0]
    transform = (d.conj() / np.abs(d))[:, None] * first
    names = []
    for a in transform @ u:
        matches = [label for label, b in zip(LABELS, REFERENCE)
                   if is_permutation(np.abs(b.conj().T @ a)**2)]
        if len(matches) != 1:
            raise ValueError("Reduction to the reference family failed. Check input precision.")
        names.append(matches[0])
    if len(set(names)) != len(u):
        raise ValueError("The normalized bases are not distinct.")
    return transform, names


def recover(bases):
    """Return one ket per minimizing ray, in the original coordinates.

    Each row states[m] is the component list for one ket. For example,
    its projector is np.outer(states[m], states[m].conj()).
    probabilities[m,b,j] and bits[m,b] keep the input basis order.
    IDs use the frame determined by the first two input bases.
    """
    u = np.asarray(bases, dtype=np.complex128)
    transform, names = align(u)
    missing = "".join(i for i in LABELS if i not in names)
    reference_states, ids = catalogue(missing)
    states = (transform.conj().T @ reference_states.T).T
    # Choose a reproducible representative, avoiding division by tiny entries.
    large = np.abs(states) > 1e-7
    first = states[np.arange(len(states)), np.argmax(large, axis=1)]
    states *= (first.conj() / np.abs(first))[:, None]
    overlaps = np.abs(states.conj() @ states.T)**2
    if not close(np.diag(overlaps), 1, 8*TOL) or np.max(overlaps - np.eye(len(ids))) > .500001:
        raise ValueError("Failed to recover distinct normalized rays.")
    probabilities = np.abs(np.einsum("bij,mi->mbj", u.conj(), states))**2
    bits = -np.sum(probabilities*np.log2(np.maximum(probabilities, np.finfo(float).tiny)), axis=2)
    expected = [1, 1, 1] + [2]*(len(u)-3)
    if (not close(probabilities.sum(axis=2), 1, 16*TOL)
            or not close(np.sort(bits, axis=1), expected, 64*TOL)):
        raise ValueError("The recovered measurements failed the entropy check.")
    return dict(states=states, ids=ids.copy(), probabilities=probabilities, bits=bits,
                sum_bits=bits.sum(axis=1), basis_labels=np.array(names), transform=transform)


def self_test():
    """Use independent known rotations to compare the recovered *sets*."""
    rng = np.random.default_rng(1729)
    for n in (4, 5):
        trials = 0
        for choice in itertools.permutations(range(5), n):
            rot, _ = np.linalg.qr(rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4)))
            u = np.stack([rot @ REFERENCE[i][:, rng.permutation(4)] for i in choice])
            u *= np.exp(2j*np.pi*rng.random((n, 1, 4)))
            missing = "".join(LABELS[i] for i in range(5) if i not in choice)
            target = (rot @ catalogue(missing)[0].T).T
            recovered = recover(u)
            # The matrix of overlaps need not be a permutation matrix, but
            # its entries of magnitude one must give a perfect matching.
            overlaps = np.abs(target.conj() @ recovered["states"].T)**2
            if not is_permutation(np.isclose(overlaps, 1, atol=1e-12, rtol=0).astype(float)):
                raise AssertionError(("Minimizing rays differ", choice))
            if not close(recovered["sum_bits"], 2*n-3, 1e-12):
                raise AssertionError(("Entropy check failed", choice))
            trials += 1
        print(f"{n} bases: {trials} ordered inputs with rotations, permutations and phases.")
        print(f"All {len(target)} rays matched per input. Each entropy sum: {2*n-3} bits.")
    invalid = [REFERENCE[:3], REFERENCE[[0, 1, 2, 2]], REFERENCE*0.99,
               np.full_like(REFERENCE, np.nan)]
    for u in invalid:
        try:
            recover(u)
        except ValueError:
            continue
        raise AssertionError("Invalid input was accepted.")
    print("Rejected wrong shape, repeated basis, wrong scale and nonfinite data.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("input", type=Path, nargs="?", help="Input .npy file with column bases")
    parser.add_argument("output", type=Path, nargs="?", help="New .npz file for the result")
    args = parser.parse_args()
    if args.input is None and args.output is None:
        self_test()
    elif not args.input or not args.output:
        parser.error("Supply both file paths, or neither for self-tests.")
    elif args.input.suffix != ".npy" or args.output.suffix != ".npz":
        parser.error("Use a .npy input file and a .npz output file.")
    else:
        try:
            answer = recover(np.load(args.input, allow_pickle=False))
            with args.output.open("xb") as fp:
                np.savez_compressed(fp, **answer)
        except (OSError, ValueError) as exc:
            parser.error(str(exc))
        print(f"Wrote {len(answer['states'])} rays to {args.output}.")
