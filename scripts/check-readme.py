"""Compare the mathematical examples and Lean excerpts with the shipped sources."""
from fractions import Fraction
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
app = root / "ShapeAnalysis/Applications"
pentagon = app / "Pentagon"
readme = (root / "README.md").read_text()
pages = ["semantics", "polygon", "enclosures", "simplicity", "affine-variation",
         "right-minimum", "rectangles", "scalene", "second-variation"]
docs = {s: (root / f"docs/{s}.md").read_text() for s in pages}


def blocks(text):
    return re.findall(r"^```lean\n(.*?)^```$", text, re.M | re.S)


def check_excerpt(src, start, end, text):
    code = src.read_text()
    excerpt = code[code.index(start):code.index(end, code.index(start))].rstrip()
    if not any(excerpt in block for block in blocks(text)):
        raise SystemExit(f"Displayed proof differs from {src.name} at {start}")


check_excerpt(pentagon / "Matrix.lean", "theorem checked :", "#intval2lean_check", readme)
check_excerpt(app / "ScaleneTriangle.lean", "theorem laplacian_bounds :", "#intval2lean_check", docs["scalene"])
check_excerpt(app / "TriangleSimplicity/TriangleSimplicity/Theorem.lean",
              "theorem second_dirichlet_eigenvalue_is_simple", "theorem main", readme)

# A declaration may stop at its type. Some excerpts omit a proof between lines.
for page, text in docs.items():
    targets = re.findall(r"\]\((\.\./[^)#]+\.lean)(?:#[^)]*)?\)", text)
    sources = [(root / "docs" / path).read_text() for path in set(targets)]
    for block in blocks(text):
        for excerpt in re.split(r"\n(?=theorem )", block.strip()):
            if not any(excerpt.strip() in source for source in sources):
                raise SystemExit(f"{page}.md has a stale or unlinked Lean excerpt\n{excerpt}")


def check_bounds(src, data, region, text):
    theorem = src.read_text().split("theorem laplacian_bounds :")[1].split(":= by")[0]
    if not any("theorem laplacian_bounds :" + theorem.rstrip() in code for code in blocks(text)):
        raise SystemExit(f"Missing Lean statement from {src.name}")
    bounds = re.findall(r"Set\.Ioo ([0-9.]+) ([0-9.]+)", theorem)
    values = [Fraction(s) for s in re.findall(r"def (?:lo|hi) : ℚ := (\S+)", data.read_text())]
    if len(bounds) != 2 or len(values) != 4:
        raise SystemExit(f"Expected two intervals for {src.name}")
    for k, (lo, hi) in enumerate(bounds, 1):
        if rf"{lo} &< \lambda_{k}({region}) < {hi}" not in text:
            raise SystemExit(f"Displayed endpoints differ at rank {k} for {src.name}")
        l, u = values[2*k-2:2*k]
        if not Fraction(lo) <= l < u <= Fraction(hi):
            raise SystemExit(f"Rounding error at rank {k} for {src.name}")


check_bounds(app / "Pentagon.lean", pentagon / "Data.lean", r"\Omega", readme)
check_bounds(app / "Pentagon.lean", pentagon / "Data.lean", r"\Omega", docs["enclosures"])
check_bounds(app / "ScaleneTriangle.lean", app / "ScaleneTriangle/Data.lean", "T", docs["scalene"])


# Keep the numerical results in the README tied to the two closed theorems.
doublet = (app / "EquilateralSplitting.lean").read_text().split("theorem doublet :")[1].split(":= by")[0]
dilation = (pentagon / "Variation.lean").read_text().split("theorem dilation_curvature :")[1].split(":= by")[0]
slopes = re.findall(r"eigen Ω stretch [23]\) \(?(-?[\d.]+)\)? \(Ioi 0\)", doublet)
if len(slopes) != 2 or f"exactly ${slopes[0]}$ and ${slopes[1]}$" not in readme:
    raise SystemExit("README differs from the equilateral splitting theorem")
lo, hi = dilation.split("∈ Ioo ")[1].split()
if rf"{lo}\lt\lambda_1''(0)\lt{hi}" not in readme:
    raise SystemExit("README differs from the pentagon second derivative")

# The certification guide quotes exact or outward-rounded endpoints from Tests/.
certification = (root / "docs/certification.md").read_text()


def intervals(name):
    source = (root / "Tests" / f"{name}.lean").read_text()
    endpoints = re.findall(r"Set\.I(?:cc|oo) \(\((\d+/\d+) : ℚ\) : ℝ\) \(\((\d+/\d+) : ℚ\) : ℝ\)", source)
    return [(Fraction(a), Fraction(b)) for a, b in endpoints]


(lo, hi), = intervals("Temple")
if (lo, hi) != (Fraction("12.126319833307"), Fraction("12.132399570677")) or \
        r"12.126319833307\lt\lambda_1\lt12.132399570677" not in certification:
    raise SystemExit("Certification guide differs from the degree-eight enclosure")
(lo, hi), = intervals("Affine")
if not Fraction("60.2662") <= lo < hi <= Fraction("68.2893") or \
        r"60.2662\leq\lambda_7\leq68.2893" not in certification:
    raise SystemExit("Certification guide differs from the affine comparison")
ratios = intervals("Ratios")
if len(ratios) != 3 or not all(0 < hi - lo < Fraction(1, 10**6) for lo, hi in ratios):
    raise SystemExit("Expected three sub-micro enclosures in Tests/Ratios.lean")
