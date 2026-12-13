"""Exact K6 derivation of the sum-of-squares certificate.

A signed Pauli label on unordered edge ij means that A[i,j] is that
coordinate for i<j. The skew matrix is completed by A[j,i] = -A[i,j].
Vertex indices in the paper and here run from 1 to 6.
"""
from itertools import combinations, product
from sympy import I, Matrix, diag, expand, eye, kronecker_product, symbols

EDGES = list(combinations(range(1, 7), 2))
LABELS = (-12, 8, 5, 6, 7, -4, 9, 10, 11, 13, 14, 15, -3, 2, -1)
ROWS = ((1, 4, 5), (7, 10, 13), (6, 9, 15), (2, 12, 14), (3, 8, 11))
EDGE = {abs(k): e for k, e in zip(LABELS, EDGES)}
MATCH = [tuple(EDGE[k] for k in row) for row in ROWS]


def skew(x):
    a = {(i, i):0 for i in range(1, 7)}
    for (i, j), k in zip(EDGES, LABELS):
        a[i, j] = x[abs(k)] if k > 0 else -x[abs(k)]
        a[j, i] = -a[i, j]
    return a


def parity(values):
    v = list(values)
    return (-1)**sum(i > j for i, j in combinations(v, 2))


def blocks(a):
    """Yield edge, complementary Pfaffian residual, multiplier and two partial row sums."""
    for ix in range(1, 16):
        g = EDGE[ix]
        row, = [m for m in MATCH if g in m]
        e, f = [h for h in row if h != g]
        u, v = g
        i, j = e
        k, l = f
        sign = parity(e+f+g)
        pf = a[i, j]*a[k, l] - a[i, k]*a[j, l] + a[i, l]*a[j, k]
        left = a[u, i]*a[v, i] + a[u, j]*a[v, j]
        right = a[u, k]*a[v, k] + a[u, l]*a[v, l]
        yield ix, g, sign*a[u, v], pf, a[i, j]*a[k, l], left, right


def main():
    for m in MATCH:
        if sorted(sum(m, ())) != list(range(1, 7)):
            raise AssertionError("not a perfect matching")
    if sorted(sum(MATCH, ())) != EDGES:
        raise AssertionError("not a one-factorization")
    x = symbols('b0:16')
    a = skew(x)
    lhs = 0
    for r, m in zip(ROWS, MATCH):
        i, j, k = r
        u, v, w = [a[e] for e in m]
        monomial = parity(sum(m, ()))*u*v*w
        if monomial != x[i]*x[j]*x[k]:
            raise AssertionError("wrong sign for a matching")
        lhs += 2*(3*x[0]*monomial-(u*v)**2-(u*w)**2-(v*w)**2)
    rhs = 0
    for ix, g, signed, pf, prod, left, right in blocks(a):
        rhs += 2*prod*(x[0]*signed-pf) - left*right
        print(f"{ix:2d}   {g[0]}{g[1]}   {str(left):<24s} {right}")
    if expand(lhs-rhs) != 0:
        raise AssertionError("the graph regrouping must hold before imposing any constraint")
    print("Unconstrained identity in 16 independent variables: zero residue.")
    # Verify only degree-four pure-state constraints here, not the degree-eight SOS.
    sigma = (eye(2),Matrix([[0,1],[1,0]]),Matrix([[0,-I],[I,0]]),diag(1,-1))
    symbols8 = symbols("z0:8",real=True)
    psi = Matrix([symbols8[i]+I*symbols8[i+4] for i in range(4)])
    b = [expand((psi.H*kronecker_product(p,q)*psi)[0]) for p,q in product(sigma,repeat=2)]
    pure = skew(b)
    for ix, g, signed, pf, _, left, right in blocks(pure):
        if expand(b[0]*signed-pf) != 0:
            raise AssertionError(("complementary Pfaffian", ix))
        if expand(left+right) != 0:
            raise AssertionError(("orthogonality", ix))
    for u in range(1,7):
        if expand(sum(pure[u,w]**2 for w in range(1,7))-b[0]**2) != 0:
            raise AssertionError(("row length", u))
    print("Pure-state check: all 15 complementary Pfaffians and 21 row dot products agree.")


if __name__ == "__main__":
    main()
