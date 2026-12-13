"""Exact check of all Pauli equality candidates against the published matrices.

The flags in the CSV are ordered y,z,r,s,t,u. A 1 denotes a closed edge.
The continuous lower bound is proved in Lean. This finite check independently
examines equality using Pauli eigenprojectors and exact dyadic probabilities.
"""
from collections import Counter
from csv import writer
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from sympy import I, Matrix, Rational, diag, expand, eye, kronecker_product, trace
from exact_certificate import ROWS

# Columns in the original computational basis, directly from §2.1 and §2.3.
V = Matrix([[1, 1, 1, 1], [-1, 1, 1, -1], [-1, -1, 1, 1], [-1, 1, -1, 1]]) / 2
F = Matrix([[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, -1, 1], [1, -1, 1, -1]]) / 2
EDGES = ((1, 2), (0, 3), (0, 1), (2, 3), (0, 2), (1, 3))


def edge_matrix(index, first, second):
    a, b = (1 if first else I), (1 if second else I)
    if index == 2:
        return Matrix([[1, 1, 1, 1], [1, 1, -1, -1], [-a, a, b, -b], [a, -a, b, -b]]) / 2
    if index == 3:
        return Matrix([[1, 1, 1, 1], [a, -a, b, -b], [-1, -1, 1, 1], [a, -a, -b, b]]) / 2
    return Matrix([[1, 1, 1, 1], [a, -a, b, -b], [a, -a, -b, b], [-1, -1, 1, 1]]) / 2


def check(cond, label):
    if not cond:
        raise AssertionError(label)


def pauli_projectors():
    sigma = [eye(2), Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1)]
    ops = [kronecker_product(x, y) for x, y in product(sigma, repeat=2)]
    lines = []
    for i, j, k in combinations(range(1, 16), 3):
        if ops[i]*ops[j] in (ops[k], -ops[k]):
            lines.append((i, j, k))
    check(len(lines) == 15, "15 maximal commuting triples")
    for line in lines:
        i, j, _ = line
        for a, b in product((1, -1), repeat=2):
            rho = (eye(4)+a*ops[i]) * (eye(4)+b*ops[j]) / 4
            check(trace(rho) == 1 and rho == rho.H and (rho*rho-rho).applyfunc(expand).is_zero_matrix,
                  "normalized rank-one projector")
            yield line, rho


def probability_bits(p):
    h = 0
    for q in p:
        if q != 0:
            # All nonzero probabilities in this test are 1, 1/2, 1/4.
            check(q in (1, Rational(1, 2), Rational(1, 4)), f"unexpected probability {q}")
            h += q * {1: 0, Rational(1, 2): 1, Rational(1, 4): 2}[q]
    check(sum(p) == 1, "probability normalization")
    return h


def main():
    check(V.H*V == eye(4), "orthonormal vertex frame")
    candidates = list(pauli_projectors())
    check(len(candidates) == 60 and len({tuple(m) for _, m in candidates}) == 60,
          "60 distinct pure states")
    density = [(V*rho*V.H).applyfunc(expand) for _, rho in candidates]
    supports = [tuple(i for i in range(4) if rho[i, i] != 0) for _, rho in candidates]

    @lru_cache(None)
    def entropies(i, a=0, b=0):
        B = eye(4) if i == 0 else F if i == 1 else edge_matrix(i, a, b)
        check(B.H*B == eye(4), "basis unitarity")
        return [probability_bits([expand(w) for w in (B.H*m*B).diagonal()]) for m in density]

    summary = Counter()
    csv_rows = []
    full = {i for i, (line, _) in enumerate(candidates) if line not in ROWS}
    vertices = [eye(4).col(k) for k in range(4)]
    unordered = list(combinations(range(4), 2))
    explicit = vertices + [vertices[i]+s*vertices[j] for i, j in unordered for s in (1, -1)]
    explicit += [Matrix([1]+[s[k]*(1 if k == r else I) for k in range(3)])
                 for r in range(3) for s in product((-1, 1), repeat=3)]
    ray = lambda z: tuple((z*z.H/(z.H*z)[0]).applyfunc(expand))
    check({ray(z) for z in explicit} == {tuple(candidates[i][1]) for i in full},
          "explicit list of 40 rays")
    lookup = {tuple(rho): i for i, (_, rho) in enumerate(candidates)}
    codes = {lookup[ray(z)]: f"R{k:02d}" for k, z in enumerate(explicit, start=1)}
    bases = [eye(4), F]+[edge_matrix(k, 0, 0) for k in (2, 3, 4)]
    with Path(__file__).with_name("states40.csv").open("w", newline="", encoding="utf-8") as f:
        out = writer(f)
        out.writerow(["id", "A", "B", "C", "D", "divide_by"]+
                     [f"{basis}_p{k}" for basis in "IFHJK" for k in range(4)]+
                     [f"{basis}_bits" for basis in "IFHJK"]+["sum_bits", "uniform_bases"])
        for z in explicit:
            i = lookup[ray(z)]
            probs = [[expand(t) for t in (b.H*density[i]*b).diagonal()] for b in bases]
            values = list(map(probability_bits, probs))
            uniform = "".join(b for b, h in zip("IFHJK", values) if h == 2)
            check(sum(values) == 7 and len(uniform) == 2, "explicit profile")
            out.writerow([codes[i], *[str(t).replace("I", "i") for t in z],
                          {1: "1", 2: "sqrt(2)", 4: "2"}[len(supports[i])],
                          *sum(probs, []), *values, sum(values), uniform])
    for flags in product((0, 1), repeat=6):
        selected = [e for flag, e in zip(flags, EDGES) if flag]
        degree = [sum(v in e for e in selected) for v in range(4)]
        delta = max(degree)
        h = [entropies(0), entropies(1)] + [
            entropies(k+2, *flags[2*k:2*k+2]) for k in range(3)]
        totals = [sum(hj) for hj in zip(*h)]
        check(min(totals) == 7-delta, f"grid minimum {flags}")
        actual = {i for i, value in enumerate(totals) if value == 7-delta}
        expected = {i for i in full if all(degree[v] == delta for v in supports[i])
                    and all(not set(e).issubset(supports[i]) for e in selected)}
        check(actual == expected, f"equality classification {flags}")
        if not selected:
            check(len(actual) == 40, "40 full-set minimizers")
            check(Counter(len(supports[i]) for i in actual) == {1: 4, 2: 12, 4: 24},
                  "4 vertices, 12 real midpoints, 24 full-support states")
            check(all(sorted(row[i] for row in h) == [1, 1, 1, 2, 2] for i in actual),
                  "entropy profile")
            check(all(sum(totals[i]-row[i] == 5 for i in range(60)) == 16 for row in h),
                  "16 attaining rays per four-element subset")
            check(all(min(totals[i]-row[i] for i in range(60)) == 5 for row in h),
                  "every four-element subset has an attaining state")
        if len(selected) == 1:
            check(len(actual) == 2 and all(len(supports[i]) == 1 for i in actual),
                  "only the endpoints")
        summary[(delta, 7-delta)] += 1
        csv_rows.append([*flags, *degree, delta, 7-delta, len(actual),
                         " ".join(sorted(codes[i] for i in actual))])
    with Path(__file__).with_name("grid64.csv").open("w", newline="", encoding="utf-8") as f:
        out = writer(f)
        out.writerow(["y", "z", "r", "s", "t", "u", "degA", "degB", "degC", "degD",
                      "max_degree", "minimum_bits", "minimizing_rays", "ray_ids"])
        out.writerows(csv_rows)
    print("Checked 60 distinct Pauli eigenprojectors times 64 configurations.")
    for (delta, value), n in sorted(summary.items()):
        print(f"max degree {delta}: {n} configurations, minimum {value} bits")
    print("Full-set minimizing rays: 40 (4 vertices, 12 midpoints, 24 full support).")
    print("Each single-edge configuration has precisely two minimizing endpoints.")
    print("Wrote states40.csv with exact probabilities and grid64.csv with all attaining IDs.")


if __name__ == "__main__":
    main()
