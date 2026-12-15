import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Smooth approximants to the positive part with a uniform derivative bound. -/
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace ShapeAnalysis.FEM

def rate (n : ℕ) : ℝ := n + 1

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem tendsto_rate : Tendsto rate atTop atTop :=
  tendsto_atTop_mono (fun n => show (n : ℝ) ≤ rate n from le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

def profile (t : ℝ) := t * Real.smoothTransition (t-1)

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem profile_zero {t : ℝ} (h : t ≤ 1) : profile t = 0 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem profile_id {t : ℝ} (h : 2 ≤ t) : profile t = t := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem profile_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ t, ‖deriv profile t‖ ≤ B := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 3).Nonempty from
    ⟨0, le_rfl, by norm_num⟩) (profile_smooth.continuous_deriv (by simp)).norm.continuousOn
  refine ⟨max 1 ‖deriv profile x‖, le_max_left _ _, fun t => ?_⟩
  by_cases h : t ∈ Icc (0:ℝ) 3
  · exact (hx h).trans (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  rcases not_and_or.mp h with hl | hr
  · have he : profile =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show t < 1 by linarith)] with y hy using profile_zero hy.le
    simp [he.deriv_eq]
  · have he : profile =ᶠ[𝓝 t] fun y => y := by
      filter_upwards [lt_mem_nhds (show 2 < t by linarith)] with y hy using profile_id hy.le
    simp [he.deriv_eq]

def ramp (n : ℕ) (s : ℝ) := profile (rate n * s) / rate n

theorem ramp_smooth (n : ℕ) : ContDiff ℝ ∞ (ramp n) :=
  (profile_smooth.comp (contDiff_const.mul contDiff_id)).div_const _

theorem ramp_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (ramp n) (deriv profile (rate n * s)) s := by
  have h := ((profile_smooth.differentiable (by simp) (rate n * s)).hasDerivAt.comp s
    ((hasDerivAt_id' s).const_mul (rate n))).div_const (rate n)
  rw [mul_one, mul_div_cancel_right₀ _ (rate_pos n).ne'] at h
  exact h

theorem ramp_zero {n : ℕ} {s : ℝ} (hs : rate n * s ≤ 1) : ramp n s = 0 := by
  rw [ramp, profile_zero hs, zero_div]

theorem ramp_id {n : ℕ} {s : ℝ} (hs : 2 ≤ rate n * s) : ramp n s = s := by
  rw [ramp, profile_id hs, mul_div_cancel_left₀ _ (rate_pos n).ne']

theorem ramp_bounds (n : ℕ) (s : ℝ) :
    0 ≤ ramp n s ∧ ramp n s ≤ max s 0 ∧ max s 0 ≤ ramp n s + 2 / rate n := by
  have hp := rate_pos n
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, ramp_zero (show rate n * s ≤ 1 by nlinarith)]
    exact ⟨le_rfl, le_rfl, by positivity⟩
  rw [max_eq_left h]
  have he : ramp n s = s * Real.smoothTransition (rate n*s-1) := by
    rw [ramp, profile, mul_assoc, mul_div_cancel_left₀ _ hp.ne']
  have h0 : 0 ≤ ramp n s := he.symm ▸ mul_nonneg h (Real.smoothTransition.nonneg _)
  refine ⟨h0, he.le.trans (mul_le_of_le_one_right h (Real.smoothTransition.le_one _)), ?_⟩
  rcases le_total 2 (rate n * s) with hi | hi
  · rw [ramp_id hi]
    exact le_add_of_nonneg_right (by positivity)
  · exact (le_div_iff₀ hp).mpr ((mul_comm ..).le.trans hi) |>.trans (le_add_of_nonneg_left h0)

end ShapeAnalysis.FEM
