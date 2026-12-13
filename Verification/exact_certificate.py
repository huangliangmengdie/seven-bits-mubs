"""An exact, stand-alone polynomial check over Q[i]. Run with Python and SymPy."""
from itertools import product
from sympy import I, Matrix, diag, expand, eye, kronecker_product, symbols

# Rows in the order I, F, H, J, K. Labels are 4*i+j for (I,X,Y,Z).
ROWS = ((1, 4, 5), (7, 10, 13), (6, 9, 15), (2, 12, 14), (3, 8, 11))
# Five entries (i,j,s,k,l) represent the form b_i b_j + s b_k b_l.
FORMS = (
    (2, 3, -1, 6, 7), (1, 3, -1, 13, 15), (1, 2, -1, 9, 10),
    (8, 12, -1, 9, 13), (2, 7, -1, 3, 6), (1, 7, 1, 8, 14),
    (1, 6, 1, 11, 12), (4, 12, -1, 7, 15), (2, 11, 1, 4, 13),
    (1, 11, 1, 6, 12), (1, 10, -1, 2, 9), (4, 8, -1, 6, 10),
    (2, 15, 1, 5, 8), (1, 15, -1, 3, 13), (1, 14, 1, 7, 8),
)


def require_zero(expr, label):
    residue = expand(expr)
    if residue != 0:
        raise AssertionError(f"{label} failed, residue = {residue}")
    print(f"{label}: exact residue = 0")


def main():
    sigma = (eye(2), Matrix([[0, 1], [1, 0]]),
             Matrix([[0, -I], [I, 0]]), diag(1, -1))
    ops = [kronecker_product(a, b) for a, b in product(sigma, repeat=2)]
    if sorted(sum(ROWS, ())) != list(range(1, 16)):
        raise AssertionError("The rows must partition the 15 Pauli labels.")
    for i, j, k in ROWS:
        if ops[i] * ops[j] != ops[k] or ops[j] * ops[i] != ops[k]:
            raise AssertionError(f"The row {(i,j,k)} is not oriented correctly.")
    u, v = symbols("u0:4", real=True), symbols("v0:4", real=True)
    psi = Matrix([x + I*y for x, y in zip(u, v)])
    b = [expand((psi.H * op * psi)[0]) for op in ops]
    require_zero(sum(t*t for t in b[1:]) - 3*b[0]**2, "Pauli purity")
    correction = 0
    for i, j, k in ROWS:
        x, y, z = b[i], b[j], b[k]
        correction += 3*b[0]*x*y*z - (x*y)**2 - (y*z)**2 - (z*x)**2
    cert = sum((b[i]*b[j] + s*b[k]*b[l])**2 for i, j, s, k, l in FORMS)
    require_zero(2*correction - cert, "Fifteen squares")

    # The scalar proof uses two elementary-symmetric identities and one
    # reduction to the variables S, P, Q. The entropy inequality itself is
    # proved in Lean, including distributions with zero probabilities.
    x, y, z = symbols("x y z", real=True)
    S, P, Q = x*x + y*y + z*z, x*y*z, (x*y)**2 + (y*z)**2 + (z*x)**2
    a, b_, c, d = ((1+x+y+z)/4, (1+x-y-z)/4, (1-x+y-z)/4, (1-x-y+z)/4)
    require_zero(16*(a*b_*c + a*b_*d + a*c*d + b_*c*d) - (1-S+2*P),
                 "Simplex cubic")
    require_zero(256*a*b_*c*d - ((1-S)**2 + 8*P - 4*Q), "Simplex quartic")
    A = 1-S
    U = sum(t*t*(1-t*t)**2 for t in (x, y, z))
    require_zero(U-4*A*(3*P-Q) - (S*A*A + (1+7*A)*Q + 3*P*P - 12*A*P),
                 "Small-energy polynomial")


if __name__ == "__main__":
    main()
