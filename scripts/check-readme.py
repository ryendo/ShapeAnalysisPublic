"""Keep the displayed proofs in sync with the checked Lean sources."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
blocks = re.findall(r"^```lean\n(.*?)^```$", (root / "README.md").read_text(), re.M | re.S)
for name in ("Matrix", "Temple"):
    src = (root / "Tests" / f"{name}.lean").read_text()
    theorem = src[src.index("theorem checked :"):src.index("#intval2lean_check checked")].rstrip()
    if src not in blocks or theorem + "\n" not in blocks:
        raise SystemExit(f"README differs from Tests/{name}.lean")

app = root / "ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Theorem.lean"
src = app.read_text()
theorem = src[src.index("theorem second_dirichlet_eigenvalue_is_simple"):src.index("theorem main")]
if not any(theorem in block and block.startswith("import TriangleSimplicity.MomentCertified\n")
           for block in blocks):
    raise SystemExit("README differs from the triangle simplicity theorem")
