import ShapeAnalysis.Numerics.FEM.Nodes

/-! Executable P1 matrices divided by the area of the parent triangle. -/
namespace ShapeAnalysis.FEM
open ShapeAnalysis.FEM.Lattice

def Frame.massUnit (i j : Fin 3) : ℤ := 1 + if i = j then 1 else 0

def orientedDet (x y : Fin 3 → ℚ) :=
  (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2)

/-- Vertices can be supplied in either orientation. -/
structure RatTriangle where
  x : Fin 3 → ℚ
  y : Fin 3 → ℚ
  valid : orientedDet x y ≠ 0

namespace RatTriangle
variable (T : RatTriangle)

def dx (i : Fin 3) :=
  ![T.y 1 - T.y 2, T.y 2 - T.y 0, T.y 0 - T.y 1] i / orientedDet T.x T.y

def dy (i : Fin 3) :=
  ![T.x 2 - T.x 1, T.x 0 - T.x 2, T.x 1 - T.x 0] i / orientedDet T.x T.y

def energy (i j : Fin 3) := T.dx i * T.dx j + T.dy i * T.dy j

variable {d n : ℕ} (E : Numbering d n)

def stiffness : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => assemble d T.energy (E.node i) (E.node j)

def mass : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (assemble d Frame.massUnit (E.node i) (E.node j) : ℤ) / (4^d * 12 : ℚ)

end RatTriangle
end ShapeAnalysis.FEM
