import TriangleSimplicity.WaveEnergy
import TriangleSimplicity.Collapse

/-! From physical mass and energy identities on the two wings to the
Ritz upper estimate. The section coordinate is normalized by the apex
height. The horizontal wing parameter increases away from the apex. -/
noncomputable section
open MeasureTheory Real Set ShapeAnalysis ShapeAnalysis.Triangle
namespace TriangleSimplicity.Ritz
open Fibre Collapse

def mSec (P : ℝ → ℝ) (d t : ℝ) :=
  ∫ v in (0:ℝ)..height d t, waveTrial P d t v^2

def xSec (P : ℝ → ℝ) (d t : ℝ) :=
  ∫ v in (0:ℝ)..height d t, (_root_.deriv (fun u => waveTrial P d u v) t)^2

def ySec (P : ℝ → ℝ) (d t : ℝ) :=
  ∫ v in (0:ℝ)..height d t, (_root_.deriv (waveTrial P d t) v)^2

def wingMass (P : ℝ → ℝ) (y l : ℝ) :=
  delta y*l*y * ∫ t in (0:ℝ)..1, mSec P (delta y) t

def wingEnergy (P : ℝ → ℝ) (y l : ℝ) :=
  y/(delta y*l)*(∫ t in (0:ℝ)..1, xSec P (delta y) t) +
    delta y*l/y*(∫ t in (0:ℝ)..1, ySec P (delta y) t)

theorem sections_wide {P : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hu : d ≤ 0.375)
    (hp : Differentiable ℝ P) (hpc : Continuous (_root_.deriv P)) :
    IntervalIntegrable (mSec P d) volume 0 1 ∧
    IntervalIntegrable (xSec P d) volume 0 1 ∧
    IntervalIntegrable (ySec P d) volume 0 1 := by
  have hh : ∀ t ∈ Icc (0:ℝ) 1, height d t ≠ 0 := fun _ ht => (height_pos_wide hd hu ht).ne'
  have hc : Continuous (height d) := (show Differentiable ℝ (height d) from
    fun t => (change_height d t).differentiableAt).continuous
  have hP := hp.continuous
  refine ⟨ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_,
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_,
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_⟩
  · refine (hP.pow 2).continuousOn.congr fun t ht => ?_
    exact mass_wave (height_pos_wide hd hu ht) _
  · have c : ContinuousOn (fun t => (_root_.deriv P t)^2 +
        (3+4*π^2)/12 * (P t*(-2*d)/height d t)^2) (Icc 0 1) :=
      (hpc.pow 2).continuousOn.add (continuousOn_const.mul
        (((hP.mul continuous_const).continuousOn.div hc.continuousOn hh).pow _))
    refine c.congr fun t ht => ?_
    have h := height_pos_wide hd hu ht
    have e (v) : _root_.deriv (fun u => waveTrial P d u v) t =
        horizontal (P t) (_root_.deriv P t) (height d t) (-2*d) v :=
      (wave_x (hp t).hasDerivAt (change_height d t) h v).deriv
    unfold xSec
    simp_rw [e]
    exact Fibre.gram h _ _ _
  · have c : ContinuousOn (fun t => (P t/height d t)^2*π^2) (Icc 0 1) :=
      ((hP.continuousOn.div hc.continuousOn hh).pow 2).mul continuousOn_const
    refine c.congr fun t ht => ?_
    have e (v) : _root_.deriv (waveTrial P d t) v =
        transverse (P t) (height d t) v := (wave_v _ _ _).deriv
    unfold ySec
    simp_rw [e]
    exact norm_wave_v (height_pos_wide hd hu ht) _

private theorem scale_identity {y d l : ℝ} (hy : 0 < y) (hd : 0 < d) (hl : 0 < l)
    (he : d^3 = (2*y)^2) (M X Y : ℝ) :
    d^2 * ((y/(d*l)*X+d*l/y*Y)/4 - π^2/(2*y)^2 * (d*l*y*M)) - 21.1*(d*l*y*M) =
      d*y*(X/(4*l) + l*((Y-π^2*M)/d - 21.1*M)) := by
  rw [← he]
  field_simp
  ring_nf
  grind

theorem physical (a : Pair) (u v : ℝ) {y l : ℝ} (hy : 0 < y) (ht : y ≤ 0.0262)
    (hl : 0 < l) :
    let P := trial a u v
    (delta y)^2 * (wingEnergy P y l / 4 - π^2/(2*y)^2 * wingMass P y l) -
      21.1*wingMass P y l = delta y*y*wing a (delta y) l u v := by
  intro P
  have hd := delta_pos hy
  have hu := delta_bound hy ht
  have hc : Continuous (_root_.deriv P) := by
    unfold P; rw [trial_derivative]; unfold blend; fun_prop
  obtain ⟨hm,hx,hv⟩ := sections_wide hd (by linarith) (trial_diff a u v) hc
  rw [← wave_energy a u v hd hu hl]
  change _ = delta y*y* ∫ t in (0:ℝ)..1, xSec P (delta y) t/(4*l) +
    l*((ySec P (delta y) t - π^2*mSec P (delta y) t)/delta y - 21.1*mSec P (delta y) t)
  have hz := hv.sub (hm.const_mul (π^2))
  have hz' := (hz.div_const (delta y)).sub (hm.const_mul 21.1)
  erw [intervalIntegral.integral_add (hx.div_const (4*l)) (hz'.const_mul l),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hz.div_const (delta y)) (hm.const_mul 21.1),
    intervalIntegral.integral_div,intervalIntegral.integral_sub hv (hm.const_mul (π^2)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact scale_identity hy hd hl (delta_cube hy) _ _ _

theorem mass_eq (P : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (ht : y ≤ 0.0262) (l : ℝ) :
    wingMass P y l = delta y*l*y * ∫ t in (0:ℝ)..1, P t^2 := by
  unfold wingMass
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t h => mass_wave (height_pos (delta_pos hy) (delta_bound hy ht) h) (P t)

theorem mass_zero {P Q : ℝ → ℝ} {y l r : ℝ} (hy : 0 < y) (ht : y ≤ 0.0262)
    (hl : 0 < l) (hr : 0 < r) (hp : Continuous P)
    (hz : wingMass P y l + wingMass Q y r = 0) (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    P t = 0 := by
  rw [mass_eq P hy ht,mass_eq Q hy ht] at hz
  have hd := delta_pos hy
  have hq : 0 ≤ ∫ u in (0:ℝ)..1, Q u^2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  by_contra hn
  have hP : 0 < ∫ u in (0:ℝ)..1, P u^2 :=
    intervalIntegral.integral_pos zero_lt_one (hp.pow 2).continuousOn (fun _ _ => sq_nonneg _)
      ⟨t,Ioo_subset_Icc_self h,sq_pos_of_ne_zero hn⟩
  exact (add_pos_of_pos_of_nonneg (mul_pos (by positivity) hP)
    (mul_nonneg (by positivity) hq)).ne' hz

/-- The remaining geometric step for a pair of trial functions. Both
forms use ordinary, unshifted physical units. No eigenvalue occurs. -/
def Lift (T : Triangle) (x y : ℝ) (p : Patch) : Prop :=
  ∃ J : (ℝ × ℝ) →ₗ[ℝ] V T, ∀ z,
    let P := trial p.left z.1 z.2
    let Q := trial p.right z.1 z.2
    let l := 1+(2*x-1)
    let r := 1-(2*x-1)
    mass (J z) = wingMass P y l + wingMass Q y r ∧
    energy (J z) = wingEnergy P y l + wingEnergy Q y r

theorem trial_input {T : Triangle} {x y : ℝ} (p : Chart T x y) (ht : y ≤ 0.0262)
    (H : ∀ q ∈ pieces, (q.lo:ℝ) ≤ 64*(2*x-1) → 64*(2*x-1) ≤ q.hi → Lift T x y q) :
    TrialInput T x y := by
  intro q hq h₁ h₂
  obtain ⟨J,hJ⟩ := H q hq h₁ h₂
  have hl : 0 < 1+(2*x-1) := by linarith [p.half]
  have hr : 0 < 1-(2*x-1) := by linarith [p.lt_one]
  refine ⟨J,delta y*y,mul_pos (delta_pos p.height) p.height,?_,?_⟩
  · intro z hz
    have h := (hJ z).1
    rw [hz,show mass (0 : V T) = 0 by simp [mass]] at h
    exact mass_zero p.height ht hl hr (Differentiable.continuous (trial_diff q.left z.1 z.2)) h.symm
  intro z
  rw [shiftedForm,(hJ z).1,(hJ z).2,mul_add (delta y*y),
    ← physical q.left z.1 z.2 p.height ht hl,← physical q.right z.1 z.2 p.height ht hr]
  ring

end TriangleSimplicity.Ritz
