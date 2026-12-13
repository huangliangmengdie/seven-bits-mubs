"""Recover the fifteen squares without reading the coefficient table.

The only inputs are the five commuting Pauli classes. A finite screen suggests
candidates. The final identity is proved by exact polynomial expansion.
Python 3.11+, SymPy. This program deliberately imports no other project file.
"""
from itertools import combinations, product
from sympy import I, Matrix, Poly, diag, expand, eye, kronecker_product, symbols

ROWS = ((1, 4, 5), (7, 10, 13), (6, 9, 15), (2, 12, 14), (3, 8, 11))
SIGMA = (eye(2), Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1))
OPS = [kronecker_product(a, b) for a, b in product(SIGMA, repeat=2)]


def biases(v):
    return [expand((v.H*op*v)[0]) for op in OPS]


def target(b):
    return sum(3*b[0]*b[i]*b[j]*b[k] - (b[i]*b[j])**2
               - (b[j]*b[k])**2 - (b[k]*b[i])**2 for i, j, k in ROWS)


def zero_samples():
    for i, j, k in ROWS:
        if OPS[i]*OPS[j] != OPS[k]:
            raise AssertionError("bad commuting class")
        basis = []
        for x, y in product((1, -1), repeat=2):
            proj = (eye(4)+x*OPS[i])*(eye(4)+y*OPS[j])
            # Pick a column and fix its phase. The four squared lengths
            # within this basis must be equal for the next construction.
            col = next(c for c in proj.columnspace() if not c.is_zero_matrix)
            basis.append(col.applyfunc(expand))
        if len({(v.H*v)[0].expand() for v in basis}) != 1:
            raise AssertionError("unequal column lengths")
        yield from basis
        # Every pair within this basis shares one Pauli eigenvalue.
        for a, b in combinations(basis, 2):
            for alpha in (3+4*I, 3-4*I):
                yield 5*a+alpha*b


def discover():
    samples = [biases(v) for v in zero_samples()]
    if not all(target(b) == 0 for b in samples):
        raise AssertionError("samples must be zeros of the homogeneous target")
    print(f"Screened {len(samples)} exact zero samples.")
    result = []
    for label in range(1, 16):
        # Pauli multiplication, with the phase discarded, is bitwise XOR.
        pairs = [(i, j) for i, j in combinations(range(1, 16), 2) if i ^ j == label]
        columns = [Matrix([b[i]*b[j] for b in samples]) for i, j in pairs]
        mat = Matrix.hstack(*columns)
        relations = mat.nullspace()
        if len(relations) != 2:
            raise AssertionError((label, "nullity", len(relations)))
        # There are two short relations. Choose the one whose first
        # nonzero column occurs earlier, without using the final answer.
        relation = min(relations, key=lambda v: next(i for i, t in enumerate(v) if t))
        terms = [(pair, x) for pair, x in zip(pairs, relation) if x]
        if len(terms) != 2:
            raise AssertionError((label, terms))
        ((i, j), a), ((k, l), b) = terms
        sign = b/a
        if sign not in (-1, 1):
            raise AssertionError("non-unit relative sign")
        result.append((i, j, int(sign), k, l))
        print(f"{label:2d}  rank {mat.cols-len(relations)}/{mat.cols}    [{i},{j}] {'+' if sign>0 else '-'} [{k},{l}]")
    return result


def main():
    forms = discover()
    variables = symbols("s0:8", real=True)
    v = Matrix([variables[i]+I*variables[4+i] for i in range(4)])
    b = [Poly(t, *variables, domain='ZZ') for t in biases(v)]
    # Check whether a uniform weight suffices, and recover that weight from
    # a nonzero leading coefficient. This step no longer uses the samples.
    poly = target(b)
    squares = sum((b[i]*b[j]+t*b[k]*b[l])**2 for i, j, t, k, l in forms)
    ratio = squares.LC()/poly.LC()
    if not (squares-ratio*poly).is_zero or ratio <= 0:
        raise AssertionError("the proposed sum of squares did not reproduce the target")
    print(f"Recovered multiplier = {ratio}.")
    print(f"Exact coefficient check in eight real variables: {len(poly.terms())} nonzero terms, zero residue.")


if __name__ == "__main__":
    main()
