import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two-point estimates from quadratic remainders on concentric balls. -/
namespace ShapeAnalysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {r C : ℝ} {L : E →L[ℝ] ℝ}

/-- The linear model at the origin is specified. At other points only
existence of a model with the same remainder constant is needed. -/
structure QuadraticControl (f : E → ℝ) (L : E →L[ℝ] ℝ) (r C : ℝ) : Prop where
  radius : 0 < r
  nonneg : 0 ≤ C
  center : ∀ z, ‖z‖ ≤ 2*r → |f z - f 0 - L z| ≤ C * ‖z‖^2
  models : ∀ y, ‖y‖ ≤ r → ∃ M : E →L[ℝ] ℝ, ∀ z, ‖z‖ ≤ 2*r →
    |f z - f y - M (z-y)| ≤ C * ‖z-y‖^2

namespace QuadraticControl
variable (h : QuadraticControl f L r C)
include h

/-- Symmetric differences at distance r estimate the change of slope.
The parallelogram identity controls both displaced points together. -/
theorem variation {y : E} (hy : ‖y‖ ≤ r) {M : E →L[ℝ] ℝ}
    (g : ∀ z, ‖z‖ ≤ 2*r → |f z - f y - M (z-y)| ≤ C * ‖z-y‖^2)
    (v : E) : |M v - L v| ≤ 3*C*r*‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hd := norm_pos_iff.mpr hv
  let t := r / ‖v‖
  have ht : 0 < t := div_pos h.radius hd
  let u := t • v
  have hu : ‖u‖ = r := by
    rw [show u = t • v from rfl,norm_smul,Real.norm_of_nonneg ht.le]
    exact div_mul_cancel₀ _ hd.ne'
  have hp : ‖y+u‖ ≤ 2*r := by linarith [norm_add_le y u]
  have hm : ‖y-u‖ ≤ 2*r := by linarith [norm_sub_le y u]
  have a := abs_le.mp (h.center _ hp)
  have b := abs_le.mp (h.center _ hm)
  have c := abs_le.mp (g _ hp)
  have d := abs_le.mp (g _ hm)
  rw [add_sub_cancel_left,hu] at c
  rw [show y-u-y = -u by abel,map_neg,norm_neg,hu] at d
  rw [map_add] at a
  rw [map_sub] at b
  have e := congrArg (C * ·) (parallelogram_law_with_norm ℝ y u)
  rw [hu] at e
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) h.nonneg
  have hdiff : |M u - L u| ≤ 3*C*r^2 := by
    apply abs_le.mpr
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e,q]
  simp only [u,map_smul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos ht] at hdiff
  apply le_of_mul_le_mul_left _ ht
  refine hdiff.trans (le_of_eq ?_)
  unfold t
  field_simp

theorem secant {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |f x - f y - L (x-y)| ≤ 5*C*r*‖x-y‖ := by
  obtain ⟨M,hm⟩ := h.models y hy
  have he := hm x (by linarith [h.radius])
  have hq := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show ‖x-y‖ ≤ 2*r by linarith [norm_sub_le x y])
      (norm_nonneg (x-y))) h.nonneg
  rw [show f x - f y - L (x-y) =
    (f x - f y - M (x-y)) + (M (x-y) - L (x-y)) by ring]
  apply (abs_add_le _ _).trans
  linarith only [he,hq,h.variation hy hm (x-y)]

end QuadraticControl
end ShapeAnalysis
