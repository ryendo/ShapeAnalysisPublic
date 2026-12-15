import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Sharp first and second transverse inequalities by completing a square.
A small extension of the interval avoids singular boundary terms. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace TriangleSimplicity.Fibre

private theorem lower_aux {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : f a = 0) (hb : f b = 0) {ε : ℝ} (he : 0 < ε) :
    (π/(b-a+2*ε))^2 * (∫ x in a..b, f x ^ 2) ≤ ∫ x in a..b, deriv f x ^ 2 := by
  let k := π/(b-a+2*ε)
  let t := fun x => k*(x-a+ε)
  let g := fun x => k*cos (t x) / sin (t x)
  have hd : 0 < b-a+2*ε := by linarith
  have hk : 0 < k := div_pos pi_pos hd
  have hs (x) (hx : x ∈ Icc a b) : sin (t x) ≠ 0 := by
    have h : 0 < x-a+ε := by linarith [hx.1]
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk h) ?_).ne'
    unfold k
    rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
    exact mul_lt_mul_of_pos_left (by linarith [hx.2]) pi_pos
  have hg (x) (hx : x ∈ Icc a b) : HasDerivAt g (-k^2-g x^2) x := by
    have ht : HasDerivAt t k x := by
      simpa using ((((hasDerivAt_id' x).sub_const a).add_const ε).const_mul k)
    convert! ((ht.cos.const_mul k).div ht.sin (hs x hx)) using 1
    unfold g
    have hn := hs x hx
    field_simp
  let F := fun x => 2*f x*deriv f x*g x + f x^2*(-k^2-g x^2)
  have hc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hf' := hf.continuous_deriv (by simp)
  have hi : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    exact (((continuousOn_const.mul hf.continuous.continuousOn).mul hf'.continuousOn).mul hc).add
      ((hf.continuous.continuousOn.pow 2).mul (continuousOn_const.sub (hc.pow 2)))
  have hz : (∫ x in a..b, F x) = 0 := by
    have der (x) (hx : x ∈ uIcc a b) : HasDerivAt (fun y => f y^2*g y) (F x) x := by
      rw [uIcc_of_le hab.le] at hx
      convert! (((hf.differentiable (by simp) x).hasDerivAt.pow 2).mul (hg x hx)) using 1
      simp [F]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der hi,ha,hb]
    ring
  have hj : IntervalIntegrable (fun x => k^2*f x^2) volume a b :=
    (hf.continuous.pow 2).intervalIntegrable _ _ |>.const_mul _
  have hp : (∫ x in a..b, k^2*f x^2 + F x) ≤ ∫ x in a..b, deriv f x^2 := by
    refine intervalIntegral.integral_mono_on hab.le (hj.add hi)
      ((hf'.pow 2).intervalIntegrable _ _) (fun x _ => ?_)
    unfold F
    linarith only [sq_nonneg (deriv f x - f x*g x)]
  rw [intervalIntegral.integral_add hj hi,hz,add_zero,intervalIntegral.integral_const_mul] at hp
  exact hp

theorem lower {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : f a = 0) (hb : f b = 0) :
    (π/(b-a))^2 * (∫ x in a..b, f x ^ 2) ≤ ∫ x in a..b, deriv f x ^ 2 := by
  let F := fun ε : ℝ => (π/(b-a+2*ε))^2 * (∫ x in a..b, f x ^ 2)
  have hc : ContinuousAt F 0 := by
    have hd : b-a+2*(0:ℝ) ≠ 0 := by linarith
    unfold F; fun_prop (disch := assumption)
  have h := le_of_tendsto (hc.continuousWithinAt (s := Ioi 0))
    (b := ∫ x in a..b, deriv f x ^ 2) (by
      filter_upwards [self_mem_nhdsWithin] with ε he using lower_aux hab hf ha hb he)
  simpa [F] using h

def mode (x : ℝ) := sin (π*x)
def coeff (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x * mode x

theorem mode_cont : ContDiff ℝ ∞ mode := (contDiff_const.mul contDiff_id).sin

theorem mode_deriv (x : ℝ) : HasDerivAt mode (π*cos (π*x)) x := by
  unfold mode
  convert! ((hasDerivAt_id' x).const_mul π).sin using 1
  ring

theorem mode_norm : (∫ x in (0:ℝ)..1, mode x^2) = 1/2 := by
  unfold mode
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x^2) pi_ne_zero,
    mul_one,mul_zero,integral_sin_sq,sin_zero,sin_pi,smul_eq_mul]
  field_simp; ring

theorem mode_energy {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : f 0 = 0) (hb : f 1 = 0) :
    (∫ x in (0:ℝ)..1, deriv f x * deriv mode x) = π^2 * coeff f := by
  have h (x) : HasDerivAt (deriv mode) (-π^2 * mode x) x := by
    rw [show deriv mode = fun t => π*cos (π*t) from funext fun t => (mode_deriv t).deriv]
    convert! (((hasDerivAt_id' x).const_mul π).cos.const_mul π) using 1
    unfold mode; ring
  have k := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := deriv mode) (v := f) (u' := fun x => -π^2*mode x) (v' := deriv f)
    (fun x _ => h x) (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
    ((continuous_const.mul mode_cont.continuous).intervalIntegrable _ _)
    ((hf.continuous_deriv (by simp)).intervalIntegrable _ _)
  simp only [ha,hb,mul_zero,sub_zero,zero_sub,
    show ∀ x, -π^2 * mode x * f x = -π^2*(f x * mode x) by intro; ring,
    intervalIntegral.integral_const_mul] at k
  simpa only [neg_mul,neg_neg,coeff,mul_comm (deriv mode _)] using k

theorem square_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (b : ℝ) :
    (∫ x in (0:ℝ)..1, (f x-b*g x)^2) = (∫ x in (0:ℝ)..1, f x^2) -
      2*b*(∫ x in (0:ℝ)..1, f x*g x)+b^2*(∫ x in (0:ℝ)..1, g x^2) := by
  have hi := (hf.pow 2).intervalIntegrable (μ := volume) 0 1
  have hj := ((hf.mul hg).intervalIntegrable (μ := volume) 0 1).const_mul (2*b)
  have hl := ((hg.pow 2).intervalIntegrable (μ := volume) 0 1).const_mul (b^2)
  simp_rw [show ∀ x, (f x-b*g x)^2 = f x^2 - 2*b*(f x*g x) + b^2*g x^2 by intro; ring]
  erw [intervalIntegral.integral_add (hi.sub hj) hl,intervalIntegral.integral_sub hi hj]
  simp only [intervalIntegral.integral_const_mul, Pi.pow_apply, Pi.mul_apply]

theorem project {f : ℝ → ℝ} (hf : Continuous f) :
    2*(coeff f)^2 ≤ ∫ x in (0:ℝ)..1, f x^2 := by
  have h := intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := 1) (by norm_num)
    (f := fun x => (f x - 2*coeff f*mode x)^2) (fun x _ => sq_nonneg _)
  rw [square_sub hf mode_cont.continuous,mode_norm] at h
  unfold coeff at *
  linarith only [h]

theorem midpoint {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (ha : g 0 = 0) (hm : g (1/2) = 0) (hb : g 1 = 0) :
    4*π^2 * (∫ x in (0:ℝ)..1, g x^2) ≤ ∫ x in (0:ℝ)..1, deriv g x^2 := by
  have l := lower (by norm_num) hg ha hm
  have r := lower (by norm_num) hg hm hb
  have eq (f : ℝ → ℝ) (hf : Continuous f) :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 (1/2)) (hf.intervalIntegrable (1/2) 1)
  rw [← eq (fun x => g x^2) (hg.continuous.pow 2),
    ← eq (fun x => deriv g x^2) ((hg.continuous_deriv (by simp)).pow 2)]
  norm_num at l r
  linarith only [l,r]

/-- A sharp quantitative spectral gap on the full vertical interval.
The first mode has squared norm one half. -/
theorem sharp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : f 0 = 0) (hb : f 1 = 0) :
    3*π^2*((∫ x in (0:ℝ)..1, f x^2)-2*coeff f^2) ≤
      (∫ x in (0:ℝ)..1, deriv f x^2) - π^2*(∫ x in (0:ℝ)..1, f x^2) := by
  let b := f (1/2)
  let g := fun x => f x - b*mode x
  have hg : ContDiff ℝ ∞ g := hf.sub (contDiff_const.mul mode_cont)
  have md : mode (1/2) = 1 := by rw [mode,← div_eq_mul_one_div, Real.sin_pi_div_two]
  have hz : mode 0 = 0 := by simp [mode]
  have ho : mode 1 = 0 := by simp [mode]
  have h := midpoint hg (by simp [g,ha,hz]) (by simp only [g,md,b,mul_one,sub_self]) (by simp [g,hb,ho])
  have dg : deriv g = fun x => deriv f x-b*deriv mode x := by
    ext x
    exact ((hf.differentiable (by simp) x).hasDerivAt.sub
      ((mode_cont.differentiable (by simp) x).hasDerivAt.const_mul b)).deriv
  rw [dg] at h
  unfold g at h
  have me := mode_energy mode_cont hz ho
  have hm : coeff mode = 1/2 := by simpa only [coeff,← sq] using mode_norm
  simp only [← sq,hm] at me
  rw [square_sub hf.continuous mode_cont.continuous,mode_norm,
    square_sub (hf.continuous_deriv (by simp)) (mode_cont.continuous_deriv (by simp)),me,
    mode_energy hf ha hb] at h
  have pos := mul_nonneg (sq_nonneg π) (sq_nonneg (b-2*coeff f))
  unfold coeff at *
  linarith only [h,pos]

end TriangleSimplicity.Fibre
