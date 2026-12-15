"""Integer certificate for one continuous family of triangle forms.

Uses only Python's standard library. See docs/Moments.md for the continuum
argument and the exact scope of this checker.
"""

from math import factorial
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
F = factorial
S = 1000
P = 10000
R = 10
K = 4
POINTS = [(500, 95000), (725, 89375), (950, 95000), (950, 622500), (500, 600000)]


def require(test):
    if not test:
        raise ValueError("failed certificate check")


def indices(r):
    return [(i, n - i) for n in range(r + 1) for i in range(n + 1)]


def moment(n, i, j):
    # (2n+2)! times the integral on the reference simplex
    require(i >= 0 and j >= 0 and i + j <= 2 * n)
    return F(i) * F(j) * (F(2 * n + 2) // F(i + j + 2))


def gram(n):
    return [[moment(n, i + k, j + l) for k, l in indices(n)] for i, j in indices(n)]


def inverse(n):
    # Bareiss-Jordan elimination, with an exact integer residual check.
    g = gram(n)
    size = len(g)
    rows = range(size)
    m = [g[i] + [F(2 * n + 2) * int(i == j) for j in rows] for i in rows]
    prev = 1
    for k in rows:
        pivot = m[k][k]
        require(pivot > 0)
        for i in rows:
            if i != k:
                v = m[i][k]
                m[i] = [(pivot * a - v * b) // prev for a, b in zip(m[i], m[k])]
        prev = pivot
    out = [[c // prev for c in row[size:]] for row in m]
    for i in rows:
        for j in rows:
            require(out[i][j] == out[j][i])
            require(
                sum(a * b for a, b in zip(g[i], out[j])) == F(2 * n + 2) * int(i == j)
            )
    return out


def positive(m):
    # Check all leading minors of an integer symmetric matrix.
    require(all(m[i][j] == m[j][i] for i in range(len(m)) for j in range(len(m))))
    prev = 1
    while m:
        p = m[0][0]
        require(p > 0)
        if len(m) == 1:
            return p
        nxt = []
        for row in m[1:]:
            v = row[0]
            out = []
            for a, b in zip(row[1:], m[0][1:]):
                z, r = divmod(p * a - v * b, prev)
                require(r == 0)
                out.append(z)
            nxt.append(out)
        prev, m = p, nxt
    raise ValueError("empty matrix")


def bubble(column):
    require(len(column) == len(indices(K)))
    q = {}
    for (i, j), c in zip(indices(K), column):
        for a, b, d in [(1, 1, c), (2, 1, -c), (1, 2, -c)]:
            z = (i + a, j + b)
            q[z] = q.get(z, 0) + d
    return q


def d1(p):
    return {(i - 1, j): i * c for (i, j), c in p.items() if i}


def d2(p):
    return {(i, j - 1): j * c for (i, j), c in p.items() if j}


def integral(p, q):
    return sum(
        a * b * moment(K + 3, i + k, j + l)
        for (i, j), a in p.items()
        for (k, l), b in q.items()
    )


def check_upper(C, x, Y, t):
    # S^2 times the pulled back energy is
    # (x^2+Y) A11 - S*x*(A12+A21) + S^2*A22.
    def slack(p, q):
        e = (
            (x * x + Y) * integral(d1(p), d1(q))
            - S * x * (integral(d1(p), d2(q)) + integral(d2(p), d1(q)))
            + S * S * integral(d2(p), d2(q))
        )
        return 50000 * (t - 1) * integral(p, q) - e

    u = list(map(bubble, C))
    require(len(u) == 2)
    return positive([[slack(p, q) for q in u] for p in u])


def energy(inv, n, x, Y):
    # Gradient moments are minus the moments of the differentiated tests.
    idx = {z: i for i, z in enumerate(indices(n))}

    def entry(i, j, k, l):
        def h(a, b, c, d):
            if (a, b) not in idx or (c, d) not in idx:
                return 0
            return inv[idx[a, b]][idx[c, d]]

        return (
            (x * x + Y) * (i + 1) * (k + 1) * h(i + 1, j, k + 1, l)
            - S
            * x
            * (
                (i + 1) * (l + 1) * h(i + 1, j, k, l + 1)
                + (j + 1) * (k + 1) * h(i, j + 1, k + 1, l)
            )
            + S * S * (j + 1) * (l + 1) * h(i, j + 1, k, l + 1)
        )

    return [[entry(i, j, k, l) for k, l in indices(R)] for i, j in indices(R)]


def lower_matrix(G, C, x, Y, t):
    # t/20 is the threshold in the form multiplied by the squared height.
    r = 20 * 4 * (R + 1) * (R + 3) * Y
    z = t * max(S * S, x * x + Y)
    require(0 < z < r)
    a = energy(G[R - 1], R - 1, x, Y)
    b = energy(G[R + 1], R + 1, x, Y)
    rows = range(len(a))
    require(len(C) == 2 and all(len(c) == len(a) for c in C))

    def element(i, j):
        penalty = sum(c[i] * c[j] for c in C)
        return 20 * P * P * (z * a[i][j] + (r - z) * b[i][j]) + r * S * S * (
            20 * penalty - P * P * t * G[R][i][j]
        )

    return [[element(i, j) for j in rows] for i in rows]


def run(data):
    G = {n: inverse(n) for n in (R - 1, R, R + 1)}
    require(len(data["threshold"]) == len(POINTS))
    require(
        all(
            type(z) is int
            for row in data["upper"] + data["lower"] + [data["threshold"]]
            for z in row
        )
    )
    for (x, Y), t in zip(POINTS, data["threshold"]):
        require((t - 1515) * S * S == 1600 * (x * x + Y - 1500 * x))
        upper = check_upper(data["upper"], x, Y, t)
        lower = positive(lower_matrix(G, data["lower"], x, Y, t))
        print(
            f"x={x}/{S}  y²={Y}/{S * S}  t={t}/20  upper=2  lower={len(G[R])}  determinant bits={upper.bit_length()},{lower.bit_length()}"
        )


if __name__ == "__main__":
    run(json.loads((ROOT / "evidence" / "MomentData.json").read_text()))
