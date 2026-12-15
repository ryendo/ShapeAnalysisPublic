"""Optional search for the two trial directions. Lean rechecks all integers.

NumPy eigenvectors are only proposals. BLAS implementations may choose a
different sign for an eigenvector, which does not change its subspace.
"""

from math import comb
import numpy as np

INTERVALS = [(0, 32), (32, 48), (48, 56), (56, 60), (60, 62), (62, 63), (63, 64)]


def forms(n=10):
    # z=|ξ|/ℓ on [0,2]. Suppress the final Bernstein coefficient to
    # impose the exterior Dirichlet condition before diagonalization.
    z, w = np.polynomial.legendre.leggauss(n + 3)
    z = z + 1

    def b(i, m):
        if not 0 <= i <= m:
            return np.zeros_like(z)
        return comb(m, i) * (z / 2)**i * (1 - z / 2)**(m - i)

    base = np.array([b(i, n) for i in range(n)])
    deriv = n / 2 * np.array([b(i - 1, n - 1) - b(i, n - 1) for i in range(n)])
    d, p = .1401, 9.87
    der = deriv * (1 - d*z) - d*base
    kinetic = (der*w)@der.T + (3 + 4*p)/12*d*d*(base*w)@base.T
    potential = (base*(w*p*z*(2 - d*z)))@base.T
    mass = (base*(w*(1 - d*z)**2))@base.T
    return kinetic, potential, mass


def columns(s):
    a, v, m = forms()
    n = len(a)
    if s == 1:
        stiffness = (a/2 + 2*v)[1:, 1:]
        mass = (2*m)[1:, 1:]
    else:
        # The two wings share precisely their value at zero.
        I = np.eye(2*n - 1)
        pull = [I[:n], I[[0] + list(range(n, 2*n - 1))]]
        lengths = [1 + s, 1 - s]
        stiffness = sum(j.T@(a/l + l*v)@j for j, l in zip(pull, lengths))
        mass = sum(l*j.T@m@j for j, l in zip(pull, lengths))
    c = np.linalg.inv(np.linalg.cholesky(mass))
    _, vec = np.linalg.eigh(c@stiffness@c.T)
    t = np.rint((c.T@vec[:, :2])*100000).astype(int)
    if s == 1:
        t = np.vstack((np.zeros((1, 2), int), t, np.zeros((n - 1, 2), int)))
    left, right = t[:n], t[[0] + list(range(n, 2*n - 1))]
    return [monomials(c) for c in (left[:, 0], left[:, 1], right[:, 0], right[:, 1])]


def monomials(b):
    n = len(b)
    b = [int(c) for c in b] + [0]
    return [sum(b[i]*comb(n, i)*comb(n-i, j-i)*(-1)**(j-i) for i in range(j+1))
            for j in range(n + 1)]


if __name__ == "__main__":
    for a, b in INTERVALS:
        f, g, h, k = columns((a + b)/128 if b < 64 else 1)
        print(f"  ⟨{a}, {b}, ⟨{f},\n    {g}⟩,\n   ⟨{h},\n    {k}⟩⟩" + ("," if b < 64 else "]"))
