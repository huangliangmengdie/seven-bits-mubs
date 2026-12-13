"""Numerical cross-checks for arbitrary angles. No floating point is used in Lean.

The matrix columns are transcribed from Scacchetti §2.1. The tests compare them
with the coordinate changes and inequalities used in the Chinese notes.
Python >= 3.10 and NumPy. Run with python continuous_check.py.
"""
from itertools import product
import numpy as np

PI = np.pi
Q = PI / 2
V = np.array([[1, 1, 1, 1], [-1, 1, 1, -1], [-1, -1, 1, 1], [-1, 1, -1, 1]]) / 2
E = ((1, 2), (0, 3), (0, 1), (2, 3), (0, 2), (1, 3))
STAR = ((1, 2, 4), (0, 2, 5), (0, 3, 4), (1, 3, 5))
TOL = 4e-12


def check(criterion, label):
    if not np.all(criterion):
        raise AssertionError(label)


def near(x, y, label):
    err = float(np.max(np.abs(x-y)))
    check(err < TOL, f"{label}, largest absolute error {err:g}")


def columns(theta):
    x, y, z, r, s, t, u = np.exp(1j * np.asarray(theta))
    f = np.array([[1, 1, 1, 1], [1, 1, -1, -1],
                  [1, -1, 1j*x, -1j*x], [1, -1, -1j*x, 1j*x]]) / 2
    h = np.array([[1, 1, 1, 1], [1, 1, -1, -1],
                  [-y, y, z, -z], [y, -y, z, -z]]) / 2
    j = np.array([[1, 1, 1, 1], [r, -r, s, -s],
                  [-1, -1, 1, 1], [r, -r, -s, s]]) / 2
    k = np.array([[1, 1, 1, 1], [t, -t, u, -u],
                  [t, -t, -u, u], [-1, -1, 1, 1]]) / 2
    return np.array([np.eye(4), f, h, j, k])


def sh(p):
    return -np.sum(p * np.log2(np.where(p > 0, p, 1)), axis=-1)


def bias(x):
    x = np.clip(np.asarray(x), -1., 1.)
    return sh(np.stack(((1+x)/2, (1-x)/2), axis=-1))


def measure(theta, w):
    # w has shape (states,4) in the vertex frame.
    b = columns(theta)
    return np.abs(np.einsum("mji,nj->nmi", b.conj(), w @ V.T))**2


def by_edges(theta, w):
    a, b, c, d = w.T
    out = [w @ V.T]
    x = 1j*np.exp(-1j*theta[0])
    out.append(np.stack([a+d+x*(b-c), a+d-x*(b-c),
                         -(a-d)+b+c, -(a-d)-b-c], axis=1)/2)
    for m in range(3):
        amps = []
        for j in (2*m, 2*m+1):
            l, r = E[j]
            z = np.exp(-1j*theta[j+1])
            for sign in (+1, -1):
                amps.append((w[:, l]+w[:, r]+sign*z*(w[:, l]-w[:, r]))/2)
        out.append(np.stack(amps, axis=1))
    return np.abs(np.stack(out, axis=1))**2


def shared(w):
    # The row label is Z1 and the column label is X2.
    m = w.reshape(-1, 2, 2) @ (np.array([[1, 1], [1, -1]])/np.sqrt(2))
    p = np.abs(m)**2
    return sh(p.sum(axis=1))+sh(p.sum(axis=2))-sh(p.reshape(-1, 4))


def rows(w):
    m = np.array([[1, 1], [1, -1]])/np.sqrt(2)
    a, b, c, d = (w @ np.kron(m, m)).T[[0, 2, 1, 3]]
    z = 2*(a*b.conj()+c*d.conj()).real
    e = 2*(a*d.conj()+b*c.conj()).real
    f = 2*(a*d.conj()-b*c.conj()).real
    det = 4*(np.abs(a*b-c*d)**2-((a*b.conj()).imag-(c*d.conj()).imag)**2)
    near(z*z+f*f-e*e, det, "complex row identity")
    check(det <= (2*(np.abs(a*b)+np.abs(c*d)))**2+TOL, "row bound")


def random_tests():
    rng = np.random.default_rng(261200039)
    margin = np.full(6, np.inf)
    maximum = 0.
    n_angles, n_states = 256, 256
    for _ in range(n_angles):
        theta = rng.uniform(-4*PI, 4*PI, 7)
        w = rng.standard_normal((n_states, 4))+1j*rng.standard_normal((n_states, 4))
        w /= np.linalg.norm(w, axis=1)[:, None]
        b = columns(theta)
        near(b.conj().transpose(0, 2, 1) @ b, np.eye(4), "unitary")
        p = measure(theta, w)
        err = np.max(np.abs(np.sort(p)-np.sort(by_edges(theta, w))))
        maximum = max(maximum, err)
        near(np.sort(p), np.sort(by_edges(theta, w)), "original and edge matrices")
        rows(w)
        i, f, h, j, k = sh(p).T
        delta = np.arccos(np.clip(np.abs(np.cos(theta[1:])), 0, 1))
        star = delta[np.asarray(STAR)]
        dstar = np.min(np.max(star, axis=1))
        expected = 4+bias(np.cos(star)).sum(axis=1)
        near(sh(measure(theta, np.eye(4))).sum(axis=1), expected, "vertex costs")
        check(expected.min() <= 4+3*bias(np.cos(dstar))+TOL, "stability witness")
        tests = np.array([i+f+j-3-shared(w), i+f+k-3-shared(w[:, [0, 2, 1, 3]]),
                          i+f+j+k-4, i+f+h+j-4, i+f+h+k-4,
                          i+f+h+j+k-4-bias(np.cos(dstar/2))])
        check(tests >= -TOL, "entropy bounds")
        margin = np.minimum(margin, tests.min(axis=1))
    print(f"Seed 261200039. Checked {n_angles*n_states} complex pure states at {n_angles} angle tuples.")
    print(f"Maximum absolute probability difference in the two frames: {maximum:.3g}.")
    print("Smallest sampled slack (random states only, in bits):")
    labels = ["IFJ + information remainder", "IFK + information remainder", "IFJK",
              "IFHJ", "IFHK", "stability lower bound"]
    for name, slack in zip(labels, margin):
        print(f"  {name:<32s} {slack:.8f}")


def finite_tests():
    # Independent list of the 60 two-qubit pure stabilizer rays.
    vertices = np.eye(4, dtype=complex)
    labels = ["v"+str(i) for i in range(4)]
    states = list(vertices)
    for n, (i, j) in enumerate(E):
        for k, z in enumerate((1, -1, 1j, -1j)):
            states.append((vertices[i]+z*vertices[j])/np.sqrt(2))
            labels.append(("HJK"[n//2] if k < 2 else "Y")+str(n)+str(k))
    for i in range(4):
        for a, b, c in product((-1, 1), repeat=3):
            v = np.array([1, a, b, c], dtype=complex)
            if i:
                v[1:] *= 1j
                v[i] *= -1j
            special = (v[1].imag != 0 and v[2] == -v[1] and v[3] == 1)
            labels.append(("F" if special else "other")+str(len(labels)))
            states.append(v/2)
    states = np.array(states)
    gram = np.abs(states @ states.conj().T)
    check(len(states) == 60 and np.max(np.abs(gram-np.eye(60))) < 0.8, "60 rays")
    group = lambda ch: {z for z in labels if z[0] == ch}
    H, J, K, F = [group(ch) for ch in "HJKF"]
    check([len(s) for s in (H, J, K, F)] == [4, 4, 4, 2], "ray groups")
    total = 0
    for theta in product((0., Q, 0.73), repeat=7):
        x, y, z, r, s, t, u = theta
        j_closed, k_closed = r == s == 0, t == u == 0
        h_closed = y == z == 0
        h, j, k = theta[1:3], theta[3:5], theta[5:]
        i0, f0, h0, j0, k0 = sh(measure(theta, states)).T

        def actual(array, value):
            check(array.min() >= value-TOL, f"下界 {theta}")
            return {z for z, val in zip(labels, array) if abs(val-value) < TOL}

        # Proposed classification of the triple and IFJK equality loci.
        tj = (J if x == Q else set()) | (H if j_closed else set())
        tk = (K if x == Q else set()) | (H if k_closed else set())
        if x == Q:
            tj |= (K if j_closed else set())
            tk |= (J if k_closed else set())
        if x == 0:
            tj |= (F if r == s == Q else set())
            tk |= (F if t == u == Q else set())
        check(actual(i0+f0+j0, 3) == tj, f"triple IFJ {theta}")
        check(actual(i0+f0+k0, 3) == tk, f"triple IFK {theta}")
        quad = {"v"+str(l) for l in range(4)
                if theta[1+STAR[l][1]] == theta[1+STAR[l][2]] == 0}
        if x == Q:
            quad |= (J if k_closed else set()) | (K if j_closed else set())
        if j_closed and k_closed:
            quad |= H
        if x == 0 and r == s == t == u == Q:
            quad |= F
        check(actual(i0+f0+j0+k0, 4) == quad, f"IFJK {theta}")
        for matching, both, hm in ((j, j_closed, j0), (k, k_closed, k0)):
            locus = both or (x == Q and h_closed) or (0 in matching and 0 in h)
            check(bool(actual(i0+f0+h0+hm, 4)) == locus, f"IFHM {theta}")
        total += 1
    print(f"Matched proposed equality loci on 60 stabilizer rays and {total} angle tuples.")
    print("The finite set tests equality witnesses only. Universal necessity needs a proof.")


def local_tests():
    # At A the three active angles are z, r, t. Each other edge stays open.
    print("Near a closed star at A. Trial-state (sum minus 4)/(D log2(1/D)):")
    for level in (3, 5, 7, 9, 11, 13, 15):
        step = 2.**(-level)
        theta = (0.38, 0.82, step, -2*step, 1.17, 0.5*step, 0.64)
        edge_cols = np.einsum("ij,mjk->mik", V.T, columns(theta)[2:])
        s = np.zeros(4, dtype=complex)
        D = 0.
        for b in edge_cols:
            c = b[:, np.argmax(np.abs(b[0, :]))].copy()
            c *= np.conj(c[0])/abs(c[0])
            c[0] = 0.
            D += np.vdot(c, c).real
            s += c/3
        s[0] = np.sqrt(1.-np.vdot(s, s).real)
        w = np.stack((s, np.eye(4)[0]))
        cost = sh(measure(theta, w)).sum(axis=1)-4
        check(0 < cost[0] < cost[1], "tangent trial beats vertex")
        print(f"  D = {D:.8e}     ratio = {cost[0]/(D*np.log2(1./D)):.7f}")


if __name__ == "__main__":
    random_tests()
    finite_tests()
    local_tests()
