"""Search for trial spaces and Riccati bounds. Only the Lean checker is trusted."""

from math import comb
from pathlib import Path
import numpy as np
import math

P = 10**8


def chain(lo, hi, B, a, b, step, gain, Q=64):
    d = lo / 1000
    K = 29600 / hi
    B = B / 10

    def V(x):
        z = abs(x) / (P * (1 + (b if x < 0 else -a) / Q))
        t = min(z * d, 0.91)
        A = 19.72 * z if d == 0 else 9.86 / d * t * (2 - t) / (1 - t) ** 2
        if A >= B:
            return min(1000, A - B)
        return K * (A - B) / (K - A)

    # enough for tail
    z = (B + 30) / 19.72 if d == 0 else (1 - 1 / math.sqrt(1 + (B + 80) * d / 9.86)) / d
    left = -math.ceil(P * (1 + b / Q) * z)
    right = (
        math.ceil(P * (1 - a / Q) * z)
        if d == 0
        else ((Q - a) * P * 1000 + Q * lo - 1) // (Q * lo)
    )
    x, p = left, 0
    fragments = [[]]
    while x < right:
        if p < -220 * P:
            if len(fragments) == 3:
                return
            p = 220 * P
            fragments.append([])
        h = min(
            max(1, int(step * P)),
            int(
                (gain if p < 0 else gain * 1.7)
                * P
                / ((0.9 if gain >= 0.3 else 0.15) + abs(p) / P)
            ),
            right - x if x >= 0 else -x,
        )
        if h <= 0:
            return
        y = x + h
        w = max(-round(B * 10**5), math.floor(min(V(x), V(y)) * 10**5) - 1)
        v = w / 10**5
        q = math.floor(p + h / 2 * (v - (p / P) ** 2)) - 4
        c = 2 * q + h * v
        if 1 + h * c / P**2 < 0:
            return
        r = (
            math.floor(
                min(p + h * (v - (q / P) ** 2), c / (1 + math.sqrt(1 + h * c / P**2)))
            )
            - 4
        )
        if r < -480 * P:
            return
        fragments[-1].append((y, q, r, w))
        x, p = y, r
        if p >= 0 and x > 0 and V(x) >= 0:
            break
    if len(fragments) != 3 or (not lo and p < 0):
        return
    return (a, b, left, fragments)


def barrier(lo, hi, B, Q=64):
    """Minimize the total tile count over the proposed windows."""
    best = [None] * (Q + 1)
    best[0] = (0, [])
    sizes = [
        (0.18, 0.39),
        (0.125, 0.36),
        (0.09, 0.33),
        (0.07, 0.30),
        (0.05, 0.25),
        (0.035, 0.21),
        (0.025, 0.16),
        (0.018, 0.14),
    ]
    for a in range(Q):
        if not best[a]:
            continue
        cost, path = best[a]
        for b in range(a + 1, Q + 1):
            for step, gain in sizes:
                row = chain(lo, hi, B, a, b, step, gain, Q)
                if row:
                    break
            if not row:
                break
            n = cost + sum(map(len, row[-1]))
            if not best[b] or n < best[b][0]:
                best[b] = (n, path + [row])
    if not best[Q]:
        raise ValueError((lo, hi, B))
    return best[Q][1]


BANDS = [
    (140, 185, 240),
    (185, 250, 245),
    (250, 335, 259),
    (335, 430, 270),
    (430, 530, 293),
    (530, 610, 310),
    (610, 660, 321),
    (660, 700, 329),
    (700, 730, 337),
    (730, 750, 343),
]


def forms(n=10):
    # z=|ξ|/ℓ on [0,2]. Suppress the final Bernstein coefficient to
    # impose the exterior Dirichlet condition before diagonalization.
    z, w = np.polynomial.legendre.leggauss(n + 3)
    z = (z + 1) / 2
    w = w / 2

    def b(i, m):
        if not 0 <= i <= m:
            return np.zeros_like(z)
        return comb(m, i) * (z) ** i * (1 - z) ** (m - i)

    base = np.array([b(i, n) for i in range(n)])
    deriv = n * np.array([b(i - 1, n - 1) - b(i, n - 1) for i in range(n)])

    p, dp = (4 - 3 * z) * base, (4 - 3 * z) * deriv - 3 * base
    m, g = (p * w) @ p.T, (base * w) @ base.T
    return (16 / 9) * ((dp * w) @ dp.T + 31.86 * g), 9.87 * (16 * g - m), m


K, V, M = forms()


def columns(s, d):
    a, v, m = d * d * K, V / d, M
    n = len(a)
    if s == 1:
        stiffness = (a / 2 + 2 * v)[1:, 1:]
        mass = (2 * m)[1:, 1:]
    else:
        # The two wings share precisely their value at zero.
        I = np.eye(2 * n - 1)
        pull = [I[:n], I[[0] + list(range(n, 2 * n - 1))]]
        lengths = [1 + s, 1 - s]
        stiffness = sum(j.T @ (a / l + l * v) @ j for j, l in zip(pull, lengths))
        mass = sum(l * j.T @ m @ j for j, l in zip(pull, lengths))
    c = np.linalg.inv(np.linalg.cholesky(mass))
    _, vec = np.linalg.eigh(c @ stiffness @ c.T)
    t = np.rint((c.T @ vec[:, :2]) * 1000000).astype(int)
    if s == 1:
        t = np.vstack((np.zeros((1, 2), int), t, np.zeros((n - 1, 2), int)))
    left, right = t[:n], t[[0] + list(range(n, 2 * n - 1))]
    return [monomials(c) for c in (left[:, 0], left[:, 1], right[:, 0], right[:, 1])]


def monomials(b):
    n = len(b)
    b = [int(c) for c in b] + [0]
    return [
        sum(
            b[i] * comb(n, i) * comb(n - i, j - i) * (-1) ** (j - i)
            for i in range(j + 1)
        )
        for j in range(n + 1)
    ]


W = 5354228880


def mul(p, q, k=0):
    return sum(
        x * y * (W // (i + j + 1 + k)) for i, x in enumerate(p) for j, y in enumerate(q)
    )


def times(p):
    return [4 * x - 3 * y for x, y in zip(p + [0], [0] + p)]


def diff(p):
    return [i * x for i, x in enumerate(p) if i]


def terms(p, q, b, n):
    a, bp = times(p), times(q)
    m, g = mul(a, bp), mul(p, q)
    return np.array(
        [
            16 * n**3 * (100 * mul(diff(a), diff(bp)) + 3186 * g),
            9 * 10**7 * ((b - 1) * n * m - 98700 * (16 * g - m)),
        ],
        dtype=object,
    )


def wing(p, q, b, n):
    return np.stack((terms(p, p, b, n), terms(p, q, b, n), terms(q, q, b, n)), axis=1)


def test(a, b, t, n, cols):
    p, q, r, s = cols
    al, jl = wing(p, q, t, n)
    ar, jr = wing(r, s, t, n)
    A = Q**3 * (jl + jr - al - ar)
    B = Q**2 * (jl - jr + al - ar)
    C = -Q * (jl + jr)
    D = jr - jl

    def f(x, y, z):
        return 3 * A + (x + y + z) * B + (x * y + y * z + x * z) * C + 3 * x * y * z * D

    return all(
        i >= 0 and k >= 0 and i * k >= j * j
        for i, j, k in (f(a, a, a), f(a, a, b), f(a, b, b), f(b, b, b))
    )


Q = 64


def trials(l, h, t):
    def solve(a, b):
        for w in [0.5, 0.7, 0.3, 0.85, 0.15, 1.0, 0.0]:
            cols = columns(
                (a + b) / (2 * Q) if b < Q else 1, (w * h + (1 - w) * l) / 1000
            )
            if test(a, b, t, h, cols) and test(a, b, t, l, cols):
                return [(a, b, cols)]
        if a + 1 == b:
            raise ValueError((a, b))
        m = (a + b) // 2
        return solve(a, m) + solve(m, b)

    return solve(0, Q)


def pack(tile):
    n = 0
    for i in tile:
        assert abs(i) < 5 * 10**10
        n = n * 10**11 + i + 5 * 10**10
    return n


def run(row):
    a, b, left, parts = row
    coords = [a, b, left] + [ts[-1][0] for ts in parts]
    out = ", ".join(map(str, coords))
    for ts in parts:
        nums = [str(pack(t)) for t in ts]
        out += (
            ",\n    ["
            + ",\n     ".join(
                ", ".join(nums[i : i + 2]) for i in range(0, len(nums), 2)
            )
            + "]"
        )
    return "⟨" + out + "⟩"


def patch(row):
    a, b, (f, g, h, k) = row
    return f"⟨{a}, {b}, ⟨{f},\n    {g}⟩,\n   ⟨{h},\n    {k}⟩⟩"


def generate():
    out = [
        "import TriangleSimplicity.BandCheck",
        "import TriangleSimplicity.RitzData",
        "",
        "-- Generated by scripts/bands.py. Every check reduces in the kernel.",
        "namespace TriangleSimplicity.Band",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 10000",
        "",
    ]
    for l, h, b in [(0, 141, 213), *BANDS]:
        rows = barrier(l, h, b)
        tests = trials(l, h, b) if l else []
        print(l, h, b, len(rows), len(tests), sum(len(f) for r in rows for f in r[-1]))
        out.extend(
            [
                f"def range{l} : Spec := ⟨{l}, {h}, {b}⟩",
                f"def runs{l} : List Run := [\n  " + ",\n  ".join(map(run, rows)) + "]",
                f"theorem lower{l} : cover range{l} 0 runs{l} := by decide +kernel",
            ]
        )
        if tests:
            out.append(
                f"def spaces{l} : List Ritz.Patch := [\n  "
                + ",\n  ".join(map(patch, tests))
                + "]"
            )
        out.append("")
    out.append("end TriangleSimplicity.Band\n")
    Path("TriangleSimplicity/BandData.lean").write_text("\n".join(out))


if __name__ == "__main__":
    generate()
