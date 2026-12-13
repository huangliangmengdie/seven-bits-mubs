"""Independent checks of the density-matrix extension.

Use the columns of the original bases. Verify 400 overlaps and the quadratic
frame identity by exact expansion, then test entropy inequalities on random
positive semidefinite inputs. Only the latter test uses floating point.
"""
import numpy as np
from sympy import Matrix, Rational, expand, eye, symbols, trace

from exact_grid import F, V, edge_matrix


def require(test, label):
    if not test:
        raise AssertionError(label)


def check_exact(bases):
    for a, u in enumerate(bases):
        for b, v in enumerate(bases):
            gram = (u.H * v).applyfunc(expand)
            wanted = eye(4) if a == b else Matrix.ones(4, 4) * Rational(1, 4)
            sq = gram.applyfunc(lambda z: expand(z * z.conjugate()))
            require(sq == wanted, (a, b, "overlaps"))
    print("All 400 squared overlaps agree exactly.")

    # Do not impose Hermiticity, positivity or trace normalization.
    m = Matrix(4, 4, symbols("m0:16"))
    lhs = sum(q**2 for b in bases for q in (b.H * m * b).diagonal())
    require(expand(lhs - trace(m)**2 - trace(m*m)) == 0, "frame identity")
    print("Complex frame identity in 16 independent entries: zero residue.")

    # For an explicitly depolarized optimal projector, purity and every
    # measurement probability are dyadic at t=1/2.
    proj = V[:, 0] * V[:, 0].H
    rho = (proj + eye(4)/4)/2
    purity = trace(rho * rho)
    require(purity == Rational(7, 16), "depolarized state purity")
    for j, u in enumerate(bases):
        p = sorted(expand(t) for t in (u.H * rho * u).diagonal())
        expected = [Rational(1, 4)] * 4 if j < 2 else [Rational(1, 8)] * 2 + [Rational(3, 8)] * 2
        require(p == expected, (j, "depolarized outcomes"))
    print("Depolarized vertex, t=1/2: purity 7/16, five distributions checked exactly.")


def check_mixed(bases):
    rng = np.random.default_rng(74016)
    # A complex Gaussian 4 x r factor gives a state of rank r almost surely.
    count = 4096
    for rank in range(1, 5):
        z = rng.normal(size=(count, 4, rank)) + 1j * rng.normal(size=(count, 4, rank))
        rho = z @ z.conj().swapaxes(-1, -2)
        rho /= np.trace(rho, axis1=-2, axis2=-1)[:, None, None]
        purity = np.sum(abs(rho)**2, axis=(-2, -1))
        probs = np.stack([(b.conj().T @ rho @ b).diagonal(axis1=-2, axis2=-1) for b in bases], axis=1)
        require(np.max(abs(probs.imag)) < 5e-14, "real probabilities")
        p = probs.real
        require(np.all(p >= -1e-15) and np.max(abs(p.sum(axis=-1)-1)) < 5e-14, "simplex")
        require(np.max(abs((p*p).sum(axis=(1, 2))-1-purity)) < 5e-14, "collision identity")
        ent = -(p * np.log2(np.maximum(p, np.finfo(float).tiny))).sum(axis=-1)
        correction = (1-purity)/np.log(2)
        five = ent.sum(axis=1)
        four = five[:, None] - ent
        require(np.min(five-7-correction) >= -1e-12, "five measurements")
        require(np.min(four-5-correction[:, None]) >= -1e-12, "four measurements")
        print(f"Rank {rank}: {count} random inputs, minimum slack {np.min(five-7-correction):.8f} (five)"
              f" and {np.min(four-5-correction[:, None]):.8f} (four).")


if __name__ == "__main__":
    columns = [eye(4), F] + [edge_matrix(k, 0, 0) for k in (2, 3, 4)]
    check_exact(columns)
    check_mixed([np.asarray(b, dtype=complex) for b in columns])
