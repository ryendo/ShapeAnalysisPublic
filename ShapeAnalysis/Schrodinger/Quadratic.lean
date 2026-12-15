import Intval2Lean.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Rational matrix certificates for quadratic polynomials. -/
noncomputable section
open Intval2Lean Matrix
namespace ShapeAnalysis.Schrodinger.Quadratic

def box2 (a b c : ℚ) : Boxes 2 2 :=
  !![⟨a,a⟩, ⟨b,b⟩; ⟨b,b⟩, ⟨c,c⟩]

/-- Check the two pivots by diagonal dominance of the interval remainder. -/
theorem gram (a b c : ℚ)
    (ok : Quad.LDLCheck (box2 a b c) !![1,b/a;0,1] ![a,0]) (r : ℝ) :
    0 ≤ (a:ℝ)*r^2 + 2*b*r + c := by
  let H : Reals 2 2 := !![(a:ℝ),b;b,c]
  have hen : Encloses (box2 a b c) H := by
    intro i j
    fin_cases i <;> fin_cases j <;> exact ⟨le_rfl,le_rfl⟩
  have hh : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have h := (Quad.ldl_psd _ _ ok hen hh).dotProduct_mulVec_nonneg ![r,1]
  simp only [H, dotProduct, mulVec, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val_fin_one] at h
  linarith

end ShapeAnalysis.Schrodinger.Quadratic
