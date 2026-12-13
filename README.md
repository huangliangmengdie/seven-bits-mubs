# Seven bits for five mutually unbiased bases in dimension four

[Paper · PDF](SevenBits.pdf) · [LaTeX](Manuscript/seven.tex) · [Appendices](Manuscript/angles.tex) · [中文研读稿](QuantumEntropy-CN.pdf) · [中文说明](README.zh-CN.md)

**Research preprint • 13 December 2026 • Not peer reviewed**

In four dimensions a complete family of mutually unbiased bases (MUBs) has five members. Measure a separate copy of the same state in each basis. The minimum of the sum of the five Shannon entropies is **seven bits**. At a minimum the entropies, in some order, are 1, 1, 1, 2 and 2. There are exactly 40 minimizing pure states up to global phase. For any four MUBs the minimum is five bits, with 16 minimizing rays.

For a density matrix of purity $P$, both lower bounds increase by at least $(1-P)/\ln 2$ bits. The proof keeps a signed term in a four-outcome entropy estimate, then turns the sum of those terms into fifteen squares via the Pauli relations.

## Questions and prior work

[Riccardi, Macchiavello and Maccone (2017), Eq. (51)](https://arxiv.org/abs/1701.04304) gave the value seven numerically. [Scacchetti, arXiv:2612.00039v1, §8](https://arxiv.org/pdf/2612.00039v1#page=28) listed an analytic proof as open. The following statements refer to that version. No priority claim is made.

| Result | Paper | Lean entry in `Physics` |
| --- | --- | --- |
| Five and four arbitrary MUBs, density matrices and equality counts | §§1–4a, 6 | [Universal](Proof/Physics/Universal.lean) and [explicit statements](Verification/Statements.lean) |
| All 64 edge assignments, including the seven cases left open in Conjecture 5.3 | §§5, 7 | `qFive_grid`, `grid_eq_iff` |
| Three-basis bounds and Conjecture 4.3 at all angles | Appendices A–C | `qIFJ_ge_three`, `qIFK_ge_three`, `qIFJK_ge_four` |
| Necessity of the alternatives in Proposition 4.1 | Appendix D | [Angles](Proof/Physics/Angles.lean) |
| Stability, including variation of H | Appendix E | [Stability](Proof/Physics/Stability.lean) |

The continuous parameter family is fixed by the formulas in Appendix A. The full continuous minimum, including Conjecture 5.9, is left open. The mixed-state mutual-information refinement in Appendix B and the additional asymptotic arguments in the Chinese notes are analytical arguments. The Lean project separately proves the entropy minima, classification, purity and inequalities listed above.

## Reproduce

The [proof guide](Proof/README.md) and [verification guide](Verification/README.md) give the details in Chinese. The [40 states](Verification/states40.csv) and [64 configurations](Verification/grid64.csv) can be read without installing anything.

Run these commands from the repository root on Linux. Use Python 3.11 or later in a virtual environment. The Lean checks require [elan](https://github.com/leanprover/elan), Git and internet access for the initial downloads. Lean and Mathlib are pinned to v4.36.0.

~~~bash
python -m pip install -r Verification/requirements.txt
python Verification/check_all.py
cd Proof
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean ../Verification/Statements.lean
bash replay.sh
~~~

The Python suite verifies checksums and repeats eight separate checks, including the polynomial identity and regeneration of both tables. The formal proof does not call Python. The last command replays each local module with Lean's kernel checker. [Build log](Verification/clean_build.log) · [Axiom audit](Verification/clean_audit.log) · [Kernel replay](Verification/clean_replay.log)

To rebuild the English paper, run the following from the root with TeX Live including mathpazo, microtype and TikZ. The Chinese build uses Typst and CJK fonts, as documented in [中文说明](README.zh-CN.md).

~~~bash
mkdir -p build
pdflatex -halt-on-error -output-directory=build Manuscript/seven.tex
pdflatex -halt-on-error -output-directory=build Manuscript/seven.tex
~~~

## Attribution and reuse

This is an AI-assisted preprint, released for independent review. OpenAI Codex assisted with literature searches, proof development, writing, formalization and verification scripts. No individual authorship or institutional affiliation is asserted. A Lean check applies to the stated formal theorems. The interpretation of the statements, exposition and assessment of prior work remain open to scrutiny.

Please cite *Seven Bits for Five Mutually Unbiased Bases in Dimension Four* and identify the version of `seven-bits-mubs` by its repository commit or archive checksum. Code, including Lean, Python and build configuration, is under the [MIT License](LICENSE). Manuscripts, their sources and figures, original research data and prose are under [CC BY 4.0](LICENSES/CC-BY-4.0.txt) to the extent rights are held by the contributors. Credit the project by title and link to the source. Third-party works and dependencies retain their own terms.
