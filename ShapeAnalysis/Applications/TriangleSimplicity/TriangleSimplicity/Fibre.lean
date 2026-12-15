import TriangleSimplicity.IntervalGap
import TriangleSimplicity.Collapse

/-! The sharp strip comparison on individual vertical fibres. -/
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace TriangleSimplicity.Fibre

def integral (f : ℝ → ℝ) := ∫ v in (0:ℝ)..1, f v
def sqInt (f : ℝ → ℝ) := integral fun v => f v^2
def component (f : ℝ → ℝ) := √2 * coeff f

theorem component_bound {f : ℝ → ℝ} (hf : Continuous f) : component f ^ 2 ≤ sqInt f := by
  rw [component,mul_pow, Real.sq_sqrt (by norm_num)]
  exact project hf

theorem cap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : f 0 = 0)
    {H : ℝ} (hH : 0 < H) (hu : H ≤ 1) (hout : ∀ v, H ≤ v → f v = 0) :
    (π/H)^2 * sqInt f ≤ sqInt (deriv f) := by
  have h := lower hH hf ha (hout H le_rfl)
  rw [sub_zero] at h
  have hc := hf.continuous_deriv (by simp)
  have split (g : ℝ → ℝ) (hg : Continuous g) :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 H) (hg.intervalIntegrable H 1)
  have hz : (∫ v in H..(1:ℝ), f v^2) = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hout x hx.1.le]; norm_num
  have hpos := intervalIntegral.integral_nonneg (μ := volume) hu
    (f := fun v => deriv f v^2) (fun _ _ => sq_nonneg _)
  unfold sqInt integral
  rw [← split (fun v => f v^2) (hf.continuous.pow 2),hz,add_zero,← split (fun v => deriv f v^2) (hc.pow 2)]
  exact h.trans (le_add_of_nonneg_right hpos)

theorem vertical {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : f 0 = 0)
    (hout : ∀ v, 1-d*z ≤ v → f v = 0) :
    2*π^2*z*component f^2 ≤ (sqInt (deriv f) - π^2*sqInt f)/d := by
  by_cases hh : 0 < 1-d*z
  · have ht := cap hf ha hh (sub_le_self _ (mul_nonneg hd.le hz)) hout
    have hm := component_bound hf.continuous
    have hw := Collapse.potential_floor hd (by linarith only [hh] : d*z < 1)
    refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*π^2*z by positivity)).trans ?_
    have hn := (sq_nonneg _).trans hm
    refine (mul_le_mul_of_nonneg_right hw hn).trans ?_
    rw [div_pow,div_eq_mul_inv,← inv_pow] at ht
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]
    linarith only [ht]
  have he : sqInt f = 0 := by
    unfold sqInt integral
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [hout x (le_trans (not_lt.mp hh) hx.1.le)]; norm_num
  have hm := component_bound hf.continuous
  rw [he] at hm ⊢
  have h0 : 0 ≤ sqInt (deriv f) := intervalIntegral.integral_nonneg (by norm_num)
    (f := fun v => deriv f v^2) (fun _ _ => sq_nonneg _)
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hm).trans (by simpa using div_nonneg h0 hd.le)

/-- The one-dimensional comparison can be applied before any integration
in the horizontal variable. -/
theorem local_form {d z : ℝ} (hd : 0 < d) (hb : d ≤ 0.1401) (hz : 0 ≤ z)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Continuous g)
    (ha : f 0 = 0) (hout : ∀ v, 1-d*z ≤ v → f v = 0) :
    component g^2 + (17.7*z-21.3)*component f^2 ≤
      sqInt g + (sqInt (deriv f)-π^2*sqInt f)/d - 21.3*sqInt f := by
  have hu := vertical hd hz hf ha hout
  have hs := sharp hf ha (hout 1 (sub_le_self _ (mul_nonneg hd.le hz)))
  have he : 3*π^2/d*(sqInt f-component f^2) ≤ (sqInt (deriv f)-π^2*sqInt f)/d := by
    rw [component,mul_pow,Real.sq_sqrt (by norm_num),div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hd]
    exact hs
  have hp : (3.1415:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le _
  have hc : (21.3:ℝ) ≤ 0.102*(3*π^2/d) := by
    rw [← mul_div_assoc,le_div_iff₀ hd]; linarith only [hp,hb]
  have ht : (17.7:ℝ) ≤ 0.898*(2*π^2) := by linarith only [hp]
  linarith only [hu,he,component_bound hg,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (component_bound hf.continuous)),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hz (sq_nonneg (component f)))]

end TriangleSimplicity.Fibre
