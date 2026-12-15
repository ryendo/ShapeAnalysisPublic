import ShapeAnalysis.Inverse.Identification
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Local arguments for cells that interval separation cannot resolve. -/
open Set Filter Topology
namespace ShapeAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {f : E → F} {D : E → E →L[ℝ] F} {q : ℝ}

/-- Quantitative inverse estimate on a convex chart. The fixed map B may
use more observations than there are shape parameters. -/
theorem inverse_bound (hs : Convex ℝ S) (B : F →L[ℝ] E)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x)
    (h : ∀ x ∈ S, ‖B.comp (D x) - ContinuousLinearMap.id ℝ E‖ ≤ q)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    (1 - q) * ‖y - x‖ ≤ ‖B‖ * ‖f y - f x‖ := by
  have hc (z) (hz : z ∈ S) :
      HasFDerivWithinAt (B ∘ f) (B.comp (D z)) S z :=
    B.hasFDerivAt.comp_hasFDerivWithinAt z (hd z hz)
  have hb := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hc h hx hy
  change ‖B (f y) - B (f x) - (y - x)‖ ≤ _ at hb
  rw [← map_sub] at hb
  have hrev := abs_norm_sub_norm_le (B (f y - f x)) (y - x)
  linarith only [neg_le_abs (‖B (f y - f x)‖ - ‖y - x‖), hrev, hb, B.le_opNorm (f y - f x)]

theorem identifiesOn_of_derivative (hs : Convex ℝ S) (B : F →L[ℝ] E)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x)
    (hq : q < 1) (h : ∀ x ∈ S, ‖B.comp (D x) - ContinuousLinearMap.id ℝ E‖ ≤ q) :
    IdentifiesOn S (Setoid.ker id) f := by
  intro x y hx hy he
  have hb := inverse_bound hs B hd h hx hy
  rw [he, sub_self, norm_zero, mul_zero] at hb
  change x = y
  by_contra hn
  exact (mul_pos (sub_pos.mpr hq) (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn)))).not_ge hb

end ShapeAnalysis
