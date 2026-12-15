import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A uniform quadratic expansion implies strict differentiability. -/
open Filter Topology
namespace ShapeAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {r C : ℝ}

private theorem compare_slopes (hC : 0 < C)
    {L M : E →L[ℝ] ℝ} {x y : E} (hne : x ≠ y) (hr : 2*(‖x‖ + ‖y‖) < r)
    (h : ∀ z, ‖z‖ < r → |f z - f 0 - L z| ≤ C * ‖z‖^2)
    (g : ∀ z, ‖z‖ < r → |f z - f y - M (z-y)| ≤ C * ‖z-y‖^2) :
    |f x - f y - L (x-y)| ≤ 7*C*(‖x‖ + ‖y‖)*‖x-y‖ := by
  let R := ‖x‖ + ‖y‖
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hl : ‖x-y‖ ≤ R := norm_sub_le _ _
  have hp := hd.trans_le hl
  have hy : ‖y‖ ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  let t := R / ‖x-y‖
  have ht : 0 < t := div_pos hp hd
  let z := y + t • (x-y)
  have hz : ‖z-y‖ = R := by
    rw [show z-y = t • (x-y) by simp [z], norm_smul,Real.norm_of_nonneg ht.le]
    exact div_mul_cancel₀ _ hd.ne'
  have hu : ‖z‖ ≤ 2*R := by linarith [norm_le_norm_sub_add z y]
  change 2*R < r at hr
  have a := (h z (hu.trans_lt hr)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hu 2) hC.le)
  have b := (h y (by linarith)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hy 2) hC.le)
  have c := g z (hu.trans_lt hr)
  rw [hz] at c
  have he : |t*(M (x-y) - L (x-y))| ≤ 6*C*R^2 := by
    rw [show t*(M (x-y) - L (x-y)) =
      (f z - f 0 - L z) - (f y - f 0 - L y) - (f z - f y - M (z-y)) by
        simp [z,map_add,map_smul]; ring]
    apply (abs_sub _ _).trans
    linarith [abs_sub (f z - f 0 - L z) (f y - f 0 - L y)]
  rw [abs_mul,abs_of_pos ht] at he
  have he' : |M (x-y) - L (x-y)| ≤ 6*C*R*‖x-y‖ := by
    apply le_of_mul_le_mul_left _ ht
    refine he.trans (le_of_eq ?_)
    unfold t
    field_simp
  have hx : ‖x‖ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have he'' := (g x (by linarith)).trans (mul_le_mul_of_nonneg_left
    (show ‖x-y‖^2 ≤ R * ‖x-y‖ by rw [sq]; exact mul_le_mul_of_nonneg_right hl hd.le) hC.le)
  rw [show f x - f y - L (x-y) =
    (f x - f y - M (x-y)) + (M (x-y) - L (x-y)) by ring]
  apply (abs_add_le _ _).trans
  change _ ≤ 7*C*R*‖x-y‖
  linarith

theorem strict_of_uniform_remainder (hr : 0 < r) (hC : 0 < C)
    (h : ∀ y, ‖y‖ < r → ∃ L : E →L[ℝ] ℝ,
      ∀ x, ‖x‖ < r → |f x - f y - L (x-y)| ≤ C * ‖x-y‖^2) :
    HasStrictFDerivAt f (fderiv ℝ f 0) 0 := by
  obtain ⟨L,hL⟩ := h 0 (by simpa)
  simp only [sub_zero] at hL
  suffices hs : HasStrictFDerivAt f L 0 by
    rwa [hs.hasFDerivAt.fderiv]
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have hh : Continuous (fun p : E × E => ‖p.1‖ + ‖p.2‖) :=
    continuous_fst.norm.add continuous_snd.norm
  filter_upwards [(continuous_const.mul hh).continuousAt.eventually
    (gt_mem_nhds (show 2 * (‖(0:E)‖ + ‖(0:E)‖) < r by simpa)),
    (continuous_const.mul hh).continuousAt.eventually
    (gt_mem_nhds (show 7*C * (‖(0:E)‖ + ‖(0:E)‖) < ε by simpa))]
    with ⟨x,y⟩ hx hy
  change 2 * (‖x‖+‖y‖) < r at hx
  change 7*C * (‖x‖+‖y‖) < ε at hy
  rw [Real.norm_eq_abs]
  by_cases e : x = y
  · simp [e]
  obtain ⟨M,hM⟩ := h y (by linarith [norm_nonneg x,norm_nonneg y])
  exact (compare_slopes hC e hx hL hM).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

end ShapeAnalysis
