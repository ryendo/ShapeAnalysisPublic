import TriangleSimplicity.Rank
import Mathlib.Analysis.Real.Pi.Bounds

/-! A rational majorant for Part I, (6). The normalized wing variable
t ranges from 0 to 1, so |ξ|/ℓ = 2t. -/
noncomputable section
open MeasureTheory Real Set
namespace TriangleSimplicity.Ritz

def potential (p d l z : ℝ) :=
  (p*z*(2-d*z) + ((3+4*p)/12)*(d/l)^2)/(1-d*z)^2

theorem original {l d z : ℝ} (hd : 0 < d) (hl : 0 < l) (hz : d*z < 1) :
    potential (π^2) d l z =
    π^2/d*((1-d*z)⁻¹^2-1)+(3+4*π^2)/12*(d/(l*(1-d*z)))^2 := by
  have hh : 1-d*z ≠ 0 := by linarith
  have eq : (1-d*z)⁻¹^2-1 = d*z*(2-d*z)/(1-d*z)^2 := by
    rw [inv_pow,← one_div,div_sub_one (pow_ne_zero 2 hh)]
    congr 1; ring
  rw [eq]
  unfold potential
  field_simp

theorem factor {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    (2-a)/(1-a)^2 ≤ (2-b)/(1-b)^2 := by
  rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr (hab.trans_lt hb)))
    (sq_pos_of_pos (sub_pos.mpr hb))]
  have h : 0 ≤ 3-2*a-2*b+a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr (hab.trans hb.le)) (sub_nonneg.mpr hb.le)]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) h]

theorem majorant {d l z : ℝ} (hd : 0 < d) (hu : d ≤ 0.1401) (hl : 0 < l)
    (hz : z ∈ Icc (0:ℝ) 2) :
    potential (π^2) d l z ≤ potential 9.87 0.1401 l z := by
  have hp : π^2 ≤ 9.87 := by nlinarith [pi_lt_d4,pi_pos]
  have hz' := hz.1
  have ht : 0.1401*z < 1 := by linarith [hz.2]
  have he := mul_le_mul_of_nonneg_right hu hz'
  unfold potential
  conv_lhs => rw [add_div]
  conv_rhs => rw [add_div]
  apply add_le_add
  · rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hp hz') (factor he ht)
      (div_nonneg (by linarith) (sq_nonneg _)) (by positivity)
  · refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos (sub_pos.mpr ht)) ?_
    · exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hu hl.le) 2) (sq_nonneg _) (by norm_num)
    · exact pow_le_pow_left₀ (by linarith) (by linarith) _

def upperDensity (a : Pair) (l u v t : ℝ) :=
  3.54 * (1401/l)^2 * (blend a u v t)^2 +
  9.87 * 10000 * (40000 * (t^1*(blend a u v t)^2) - 5604 * (t^2*(blend a u v t)^2))

theorem density_bound (a : Pair) (u v : ℝ) {d l t : ℝ} (hd : 0 < d) (hu : d ≤ 0.1401)
    (hl : 0 < l) (ht : t ∈ Icc (0:ℝ) 1) :
    potential (π^2) d l (2*t)*(trial a u v t)^2 ≤ upperDensity a l u v t := by
  have ht' : 2*t ∈ Icc (0:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine (mul_le_mul_of_nonneg_right (majorant hd hu hl ht') (sq_nonneg _)).trans_eq ?_
  have hp : 0 < 1-0.1401*(2*t) := by linarith [ht.2]
  rw [trial_eval,show 10000-2802*t = 10000*(1-0.1401*(2*t)) by ring]
  unfold potential upperDensity
  rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hp.ne')]
  ring

def wing (a : Pair) (d l u v : ℝ) :=
  power (_root_.deriv (trial a u v)) 0 / (4*l) +
    l * ((∫ t in (0:ℝ)..1, potential (π^2) d l (2*t)*(trial a u v t)^2) -
        21.1 * power (trial a u v) 0)

theorem wing_le (a : Pair) (u v : ℝ) {d l : ℝ} (hd : 0 < d) (hu : d ≤ 0.1401) (hl : 0 < l) :
    wing a d l u v ≤ integralForm a l u v := by
  have hc : ContinuousOn (fun t => potential (π^2) d l (2*t)*(trial a u v t)^2) (Icc 0 1) := by
    unfold potential trial blend
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
    intro t ht
    have h : d*(2*t) < 1 := by nlinarith [ht.2]
    exact (sq_pos_of_pos (sub_pos.mpr h)).ne'
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one] : ContinuousOn
      (fun t => potential (π^2) d l (2*t)*(trial a u v t)^2) (uIcc 0 1)))
    (Continuous.intervalIntegrable (show Continuous (upperDensity a l u v) by
      unfold upperDensity blend; fun_prop) _ _) (fun _ ht => density_bound a u v hd hu hl ht)
  unfold upperDensity at hm
  have hb : Continuous (blend a u v) := by unfold blend; fun_prop
  rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm
  unfold wing integralForm power
  simp only [pow_zero,one_mul]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hm _) hl.le) _) ?_
  field_simp
  exact le_of_eq (by ring)

/-- Two independent continuous trial directions, with the actual potential
and uniform upper threshold 21.1. No discretization assumption. -/
theorem two_trials {d s : ℝ} (hd : 0 < d) (hu : d ≤ 0.1401)
    (hs : 0 ≤ s) (ht : s < 1) :
    ∃ p ∈ pieces, (p.lo:ℝ) ≤ 64*s ∧ 64*s ≤ p.hi ∧ ∀ u v,
      trial p.left u v 1 = 0 ∧ trial p.right u v 1 = 0 ∧
      trial p.left u v 0 = trial p.right u v 0 ∧
      ((∀ t ∈ Ioo (0:ℝ) 1, trial p.left u v t = 0) → u = 0 ∧ v = 0) ∧
      wing p.left d (1+s) u v + wing p.right d (1-s) u v ≤ 0 := by
  obtain ⟨p,hp,a,b,H⟩ := continuous_certificate hs ht
  refine ⟨p,hp,a,b,fun u v => ?_⟩
  obtain ⟨hl,hr,hc,he⟩ := H u v
  exact ⟨hl,hr,hc,rank hp,
    (add_le_add (wing_le _ _ _ hd hu (by linarith))
      (wing_le _ _ _ hd hu (by linarith))).trans he⟩

end TriangleSimplicity.Ritz
