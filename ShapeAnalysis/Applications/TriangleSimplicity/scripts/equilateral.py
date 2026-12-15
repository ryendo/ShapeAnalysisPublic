"""Exact symbolic cross-check for the proposed equilateral frame.

Uses SymPy. This script does not supply any theorem to Lean. The normalization
uses area averages. See docs/Equilateral.md for the coordinates and the
additional analytic facts needed to construct Doublet.Frame.
"""

from functools import cache
from itertools import combinations_with_replacement

from sympy import I, Rational as Q, expand, pi, simplify, sqrt

omega = (-1 + sqrt(3)*I)/2
freq = 2*pi*I/3


def root(k):
    return (1, omega, omega.conjugate())[k % 3]


def primitive(k):
    """Integral of exp(freq*k*t) on the unit interval."""
    return (root(k)-1)/(freq*k) if k else 1


@cache
def average(k, l):
    """Mean of exp(freq*(k*x+l*y/sqrt(3))) on the equilateral triangle."""
    assert (k+l) % 2 == 0
    h = (k+l)//2
    if k:
        return 2*(root(k)*primitive(h-k)-primitive(h))/(freq*k)
    if h:
        return 2*((root(h)-1)/(freq*h)**2 - 1/(freq*h))
    return 1


def waves(index):
    # Real part of ground mode, then real and imaginary parts of the doublet.
    modes = [(3, 3), (-3, 3), (0, -6)] if index == 0 else [(4, 6), (-5, 3), (1, -9)]
    for k, l in modes:
        for sign in (-1, 1):
            weight = Q(1, 2) if index != 2 else sign/(2*I)
            for r in (-1, 1):
                yield k*sign, l*r, r*weight/(2*I)


def moments(i, j):
    # Mass, energy, horizontal minus vertical energy, symmetric mixed term.
    values = [0]*4
    c = freq**2
    for k, l, a in waves(i):
        for m, n, b in waves(j):
            terms = (1, c*(k*m+Q(l*n, 3)), c*(k*m-Q(l*n, 3)), c*(k*n+l*m)/sqrt(3))
            for u, term in enumerate(terms):
                values[u] += a*b*average(k+m, l+n)*term
    return [simplify(expand(x)) for x in values]


def verify():
    d = Q(19683, 1600)
    expected = {
        (0, 0): [Q(3, 2), 8*pi**2, 0, 0],
        (1, 1): [Q(3, 4), 28*pi**2/3, d, sqrt(3)*d],
        (1, 2): [0, 0, -sqrt(3)*d, d],
        (2, 2): [Q(3, 4), 28*pi**2/3, -d, -sqrt(3)*d],
    }
    for i, j in combinations_with_replacement(range(3), 2):
        values = moments(i, j)
        print(i, j, *values)
        if values[:2] != [0, 0] and i != j:
            raise ValueError("nonorthogonal pair")
        if (i, j) in expected and expected[i, j] != values:
            raise ValueError((i, j, values))


if __name__ == "__main__":
    verify()
