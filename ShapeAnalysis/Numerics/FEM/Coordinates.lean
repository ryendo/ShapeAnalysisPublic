import ShapeAnalysis.Numerics.FEM.Rational
import Mathlib.Tactic.FieldSimp

/-! The two rational gradient coordinates give the inverse affine chart. -/
noncomputable section
namespace ShapeAnalysis.FEM.RatTriangle
variable (T : RatTriangle)

def vertex (i : Fin 3) : Plane := !₂[(T.x i:ℝ),(T.y i:ℝ)]

def weight (i : Fin 3) : Plane →ᵃ[ℝ] ℝ where
  toFun z := (T.dx i:ℝ) * (z 0 - T.x 2) + (T.dy i:ℝ) * (z 1 - T.y 2) +
    if i = 2 then 1 else 0
  linear := (T.dx i:ℝ) • (EuclideanSpace.proj 0).toLinearMap +
    (T.dy i:ℝ) • (EuclideanSpace.proj 1).toLinearMap
  map_vadd' z w := by simp; ring

theorem det_ne : (↑(orientedDet T.x T.y):ℝ) ≠ 0 := by exact_mod_cast T.valid

theorem node (i j : Fin 3) : T.weight i (T.vertex j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [weight,vertex,dx,dy] <;> field_simp [T.det_ne] <;> simp [orientedDet] <;> ring

theorem total (z) : ∑ i, T.weight i z = 1 := by
  simp [Fin.sum_univ_three,weight,dx,dy]
  ring

theorem reconstruct (z) : ∑ i, T.weight i z • T.vertex i = z := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three,weight,vertex,dx,dy] <;>
    field_simp [T.det_ne] <;> simp [orientedDet] <;> ring

def frame : Frame where
  vertex := T.vertex
  weight := T.weight
  node := T.node
  total := T.total
  reconstruct := T.reconstruct

end ShapeAnalysis.FEM.RatTriangle
