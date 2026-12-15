"""Regenerate exact Gram matrices and propose rounded Cholesky witnesses."""

import argparse
import json
from decimal import Decimal, localcontext

import moments as m

ROOT = m.ROOT
out = ROOT / "TriangleSimplicity"
base = "\nnamespace TriangleSimplicity.Moments\nset_option maxRecDepth 12000\nset_option maxHeartbeats 12000000\n"
end = "\nend TriangleSimplicity.Moments\n"


def emit(name, content, check):
    target = out / name
    if check:
        if target.read_bytes() != content.encode("utf-8"):
            raise SystemExit(f"Generated witness differs from {name}")
        print(f"verified {name}", flush=True)
    else:
        target.write_text(content, encoding="utf-8")
        print(f"wrote {name}", flush=True)


def rows(n, name, A, test=None):
    key = f"rows{name}"
    names = [f"{name}r{i}" for i in range(len(A))]
    s = "".join(
        f"private def {r} : Id × List ℤ := ({ij}, {v})\n"
        for r, ij, v in zip(names, m.indices(n), A)
    )
    s += f"private def {key} : Rows := [{', '.join(names)}]\n"
    if test is None:
        s += f"def {name} : Table := table {key}\n"
        test = name
    s += f"private theorem link{name} : linked {n} {test} {key} := by decide +kernel\n"
    return s


def proof(n, tag, test, left, right, goal):
    s = ""
    names = []
    size = len(m.indices(n))
    for k in range(0, size, 5):
        block = ", ".join(f"{left}r{j}" for j in range(k, min(k + 5, size)))
        names.append(f"part{k}")
        s += f"private theorem part{k} : block {test} [{block}] rows{right} := by decide +kernel\n"
    expr = names.pop()
    while names:
        expr = f"join {names.pop()} ({expr})"
    if left == right:
        # Compare the row indices before applying the test to the full product.
        s += f"""theorem {tag} : {goal} := by
  have finish {{rs : Rows}} (h : block {test} rs rows{right})
      (e : rs = rows{left}) : {goal} := by
    subst rs
    exact verified (p := {test}) link{left} link{right} h
  have h := {expr}
  exact finish h rfl
"""
    else:
        s += f"theorem {tag} : {goal} :=\n  verified link{left} link{right} ({expr})\n"
    return s


def factor(M):
    with localcontext() as c:
        c.prec = 125
        F = []
        for i, row in enumerate(M):
            f = []
            for j in range(i + 1):
                a = Decimal(row[j] - (10**10 if i == j else 0))
                b = f if j == i else F[j]
                z = a - sum(x * y for x, y in zip(f, b))
                f.append(z.sqrt() if i == j else z / b[j])
            F.append(f)
        G = [[round(x * 10**30) for x in f] + [0] * (len(F) - len(f)) for f in F]
        for i in range(len(F)):
            for j in range(len(F)):
                err = 10**60 * (M[i][j] - (10**10 if i == j else 0)) - sum(
                    a * b for a, b in zip(G[i], G[j])
                )
                m.require(abs(err) * 100 <= 10**70)
        return G


def upper(w, check):
    s = (
        "import TriangleSimplicity.MomentEntries\nimport TriangleSimplicity.MomentRows\n"
        + base
    )
    f, g = map(m.bubble, w["upper"])
    for k, a, b in (("cc", f, f), ("cd", f, g), ("dd", g, g)):
        mass = m.integral(a, b)
        x = m.integral(m.d1(a), m.d1(b))
        y = m.integral(m.d2(a), m.d2(b))
        z = m.integral(m.d1(a), m.d2(b)) + m.integral(m.d2(a), m.d1(b))
        name = "pair" + k
        s += f"def {name} : Entries := ⟨{mass},{x},{z},{y}⟩\n"
        s += f"theorem {name}_eq : entries fixedTrial.{k[0]} fixedTrial.{k[1]} = {name} := by decide +kernel\n"
    emit("MomentPairs.lean", s + end, check)


def generate(check):
    G = {}
    header = "import TriangleSimplicity.MomentCheck\n" + base
    for n in (9, 10, 11):
        G[n] = m.inverse(n)
        a, b = f"gram{n}", f"inv{n}"
        text = header + rows(n, a, m.gram(n), f"(gramZ {n})") + rows(n, b, G[n])
        text += proof(n, f"checked{n}", f"(inverseTest {n})", a, b, f"invCheck {n} {b}")
        emit(f"MomentInv{n}.lean", text + end, check)
    data = json.loads((ROOT / "evidence/MomentData.json").read_text())
    upper(data, check)
    s = header
    for name, field in [("fixedCut", "lower"), ("fixedTrial", "upper")]:
        a, b = data[field]
        s += f"def {name} : Constraint := ⟨{a},\n  {b}⟩\n"
    emit("MomentRows.lean", s + end, check)
    for i, ((x, Y), t) in enumerate(zip(m.POINTS, data["threshold"]), 1):
        M = m.lower_matrix(G, data["lower"], x, Y, t)
        A = factor(M)
        text = (
            "".join(
                f"import TriangleSimplicity.Moment{mod}\n"
                for mod in ["Rows", "Inv9", "Inv10", "Inv11"]
            )
            + base
            + "set_option Elab.async false\n"
        )
        name = f"factor{i}"
        expr = f"(lowerZ inv9 inv10 inv11 fixedCut {x} {Y} {t})"
        text += rows(10, name, A)
        text += proof(
            10, f"sign{i}", f"(residual {expr})", name, name, f"signCheck {expr} {name}"
        )
        emit(f"MomentSign{i}.lean", text + end, check)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="compare all generated Lean files without modifying them",
    )
    generate(parser.parse_args().check)
