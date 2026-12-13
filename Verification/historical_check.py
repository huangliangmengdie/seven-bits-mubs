"""Cross-check Riccardi et al., arXiv:1701.04304v1, Eqs. (46), (50), (52).

Use the column convention and computational coordinates throughout. Compare
sets of rank-one projectors, so overall phases cannot affect the counts.
"""
from csv import DictReader
from itertools import combinations, product
from pathlib import Path
from sympy import I, Matrix, Rational, expand, eye
from exact_grid import F, V, check, edge_matrix, probability_bits


def projector(x):
    y = x*x.H
    return tuple((y/y.trace()).applyfunc(expand))


def main():
    # Matrices as printed in arXiv v1, including M5 row 3 column 2.
    original = [
        eye(4),
        Matrix([[1,1,1,1], [1,1,-1,-1], [1,-1,-1,1], [1,-1,1,-1]])/2,
        Matrix([[1,1,1,1], [1,1,-1,-1], [-I,I,I,-I], [I,-I,I,-I]])/2,
        Matrix([[1,1,1,1], [I,-I,I,-I], [-1,-1,1,1], [I,-I,-I,I]])/2,
        Matrix([[1,1,1,1], [I,-I,I,-I], [I,I,-I,I], [-1,-1,1,1]])/2,
    ]
    printed = original[-1]
    check((printed.H*printed)[0,1] == Rational(1,2), "columns 1 and 2")
    ref = [eye(4), F] + [edge_matrix(i, 0, 0) for i in [2,3,4]]
    diffs = [(b+1,k+1,j+1) for b in range(5) for k,j in product(range(4),repeat=2)
             if ref[b][k,j] != original[b][k,j]]
    check(diffs == [(5,3,2)] and ref[4][2,1] == -I/2, "exactly one changed sign")
    for j, b in enumerate(ref):
        check(b.H*b == eye(4), "unitarity")
        for a in ref[:j]:
            check(all(expand(x*x.conjugate()) == Rational(1,4) for x in a.H*b), "MUB")
    print("Eq. (46) in arXiv:1701.04304v1: the printed M5 has column inner product 1/2.")
    print("The reference family differs only at M5[3,2] (1-based): +i/2 becomes -i/2.")

    lookup = {}
    values = {"1": 1, "-1": -1, "i": I, "-i": -I, "0": 0}
    with Path(__file__).with_name("states40.csv").open(encoding="utf-8", newline="") as f:
        for row in DictReader(f):
            v = V*Matrix([values[row[c]] for c in "ABCD"])
            lookup[projector(v)] = row["id"]
    states = set(lookup)
    check(len(states) == 40, "40 projectors in the original coordinates")
    entropies = {m: [probability_bits([expand(q) for q in (b.H*Matrix(4,4,m)*b).diagonal()])
                     for b in ref] for m in states}
    four = {m for m in states if sum(entropies[m][:4]) == 5}
    check(all(sum(h) == 7 for h in entropies.values()), "five bases")

    def pair(i, j, phase):
        return projector(eye(4).col(i) + phase*eye(4).col(j))

    eq50 = {pair(i,j,s*phase) for i,j,phase in
            [(0,1,1), (0,2,1), (0,3,I), (1,2,I), (1,3,1), (2,3,1)] for s in (1,-1)}
    eq52 = {pair(i,j,p) for i,j in combinations(range(4),2) for p in (1,-1,I,-I)}
    extra = {projector(Matrix([1, I*s, I*t, s*t])) for s,t in product((1,-1), repeat=2)}
    check(len(eq50)==12 and len(four)==16 and eq50 < four and four-eq50 == extra,
          "twelve examples in (50) plus four full-support rays")
    check(all(entropies[m]==[2,1,1,1,2] for m in extra), "profile for four extra rays")
    check(len(eq52)==24 and eq52 < states and len(states-eq52)==16, "twenty-four in (52)")
    check(all(all(m[5*i]==Rational(1,4) for i in range(4)) for m in states-eq52),
          "sixteen other rays are unbiased to I")
    print("Eq. (50): 12 examples, plus 4 other rays for the first four bases.")
    print("The latter have form (1, i*s, i*t, s*t)/2 with s,t = +/-1 and bits (2,1,1,1,2).")
    print("IDs:", " ".join(sorted(lookup[m] for m in extra)))
    print("Eq. (52): 24 examples, plus 16 other rays uniform in the computational basis.")
    print("IDs:", " ".join(sorted(lookup[m] for m in states-eq52)))


if __name__ == "__main__":
    main()
