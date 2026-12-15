import TriangleSimplicity.BandCost
import TriangleSimplicity.Lift
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Ritz Gluing Collapse Fibre
variable {T : Triangle} {x y : ℝ}

theorem mass_eq_wide (P : ℝ → ℝ) {y : ℝ} (_hy : 0 < y) (ht : 0.0262 < y) (l : ℝ) :
    wideMass P y l = (3/8)*l*y * ∫ t in (0:ℝ)..1, P t^2 := by
  rw [wideMass,width,if_neg ht.not_ge]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t h => mass_wave (height_pos_wide (by norm_num) (by norm_num) h) (P t)

theorem mass_zero_wide {P Q : ℝ → ℝ} {y l r : ℝ} (hy : 0 < y) (ht : 0.0262 < y)
    (hl : 0 < l) (hr : 0 < r) (hp : Continuous P)
    (hz : wideMass P y l + wideMass Q y r = 0) (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    P t = 0 := by
  rw [mass_eq_wide P hy ht,mass_eq_wide Q hy ht] at hz
  have hq : 0 ≤ ∫ u in (0:ℝ)..1, Q u^2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  by_contra hn
  have hP : 0 < ∫ u in (0:ℝ)..1, P u^2 :=
    intervalIntegral.integral_pos zero_lt_one (hp.pow 2).continuousOn (fun _ _ => sq_nonneg _)
      ⟨t,Ioo_subset_Icc_self h,sq_pos_of_ne_zero hn⟩
  exact (add_pos_of_pos_of_nonneg (mul_pos (by positivity) hP)
    (mul_nonneg (by positivity) hq)).ne' hz


theorem regular (a : Pair) (u v : ℝ) : ContDiff ℝ ∞ (blend a u v) :=
  (contDiff_const.mul (smooth_series _)).add (contDiff_const.mul (smooth_series _))

private theorem gradient (a : Pair) (u v : ℝ) :
    (∫ t in (0:ℝ)..1, xSec (shape a u v) (3/8) t) ≤ kinetic a u v ∧
    (∫ t in (0:ℝ)..1, ySec (shape a u v) (3/8) t) =
      16*π^2 * power (blend a u v) 0 ∧
    power (shape a u v) 0 ≤ 16*power (blend a u v) 0 := by
  let P := shape a u v
  let g := blend a u v
  have cc : ContDiff ℝ ∞ P := regular _ _ _
  have hp := cc.differentiable (by simp)
  have hd := cc.continuous_deriv (by simp)
  have hc : Continuous g := (regular _ _ _).continuous
  obtain ⟨_,hx,_⟩ := sections_wide (d := 3/8) (by norm_num) (by norm_num) hp hd
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) := height_pos_wide (d := 3/8) (by norm_num) (by norm_num) ht
  have he (t) (ht : t ∈ Icc (0:ℝ) 1) : P t / height (3/8) t = 4*g t := by
    rw [div_eq_iff (hh t ht).ne']
    unfold P g height
    rw [shape_eval]
    ring
  simp only [kinetic,power,pow_zero,one_mul]
  refine ⟨?_,?_,?_⟩
  · have ha : IntervalIntegrable (fun x => _root_.deriv (shape a u v) x ^ 2) volume 0 1 := (hd.pow 2).intervalIntegrable (μ := volume) 0 1
    have hb : IntervalIntegrable (fun x => blend a u v x ^ 2) volume 0 1 := (hc.pow 2).intervalIntegrable (μ := volume) 0 1
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ha (hb.const_mul 31.86)]
    apply intervalIntegral.integral_mono_on zero_le_one hx (ha.add (hb.const_mul 31.86))
    intro t ht
    have e (w) : _root_.deriv (fun u => waveTrial P (3/8) u w) t =
        horizontal (P t) (_root_.deriv P t) (height (3/8) t) (-2*(3/8)) w :=
      (wave_x (hp t).hasDerivAt (change_height _ t) (hh t ht) w).deriv
    change xSec P _ _ ≤ (_root_.deriv P t)^2 + 31.86*g t^2
    unfold xSec
    simp_rw [e]
    rw [Fibre.gram (hh t ht),mul_comm (P t),mul_div_assoc,he t ht]
    have hπ : π^2 ≤ 9.87 := by nlinarith [pi_lt_d4,pi_pos]
    linarith only [mul_le_mul_of_nonneg_right hπ (sq_nonneg (g t))]
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have e (w) : _root_.deriv (waveTrial P (3/8) t) w =
        transverse (P t) (height (3/8) t) w := (wave_v _ _ _).deriv
    change ySec P _ _ = 16*π^2*g t^2
    unfold ySec
    simp_rw [e]
    rw [norm_wave_v (hh t ht),he t ht]
    ring
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((cc.continuous.pow 2).intervalIntegrable _ _) (((hc.pow 2).intervalIntegrable _ _).const_mul 16)
  intro t ht
  change shape a u v t ^ 2 ≤ 16*blend a u v t ^ 2
  rw [shape_eval,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1,ht.2]) (sq_nonneg _)

private theorem reduce {y d l : ℝ} (hy : 0 < y) (_hd : 0 < d) (hl : 0 < l)
    (he : d^3 = (2*y)^2) (M X G B : ℝ) :
    d*(d^2 * ((y/(3/8*l)*X+3/8*l/y*(16*π^2*G))/4 -
        π^2/(2*y)^2 * (3/8*l*y*M)) - B*(3/8*l*y*M)) =
    3/8*y*(d^3 * (16/9*X/l) + l*(π^2*(16*G-M) - d*B*M)) := by
  field_simp
  linear_combination 324*l^2*π^2*(16*G-M)*he

theorem physical (a : Pair) (u v : ℝ) {l : ℝ} (hy : 0 < y) (ht : 0.0262 < y)
    (hl : 0 < l) (S : Spec) :
    let P := shape a u v
    delta y * ((delta y)^2 * (wideEnergy P y l / 4 - π^2/(2*y)^2 * wideMass P y l)
      - S.U * wideMass P y l) ≤ (3/8*y)*charge S (delta y) a l u v := by
  obtain ⟨hx,hv,hm⟩ := gradient a u v
  have hd := delta_pos hy
  dsimp only
  rw [mass_eq_wide _ hy ht,wideEnergy,width,if_neg ht.not_ge,hv]
  have hπ : π^2 ≤ 9.87 := by nlinarith [pi_lt_d4,pi_pos]
  have e := reduce hy hd hl (delta_cube hy) (power (shape a u v) 0)
    (∫ t in (0:ℝ)..1, xSec (shape a u v) (3/8) t) (power (blend a u v) 0) S.U
  have eq : (∫ t in (0:ℝ)..1, shape a u v t ^ 2) = power (shape a u v) 0 := by simp [power]
  rw [eq,e,charge]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (by norm_num)) hl.le) (by positivity))
    (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_right hπ (sub_nonneg.mpr hm)) le_rfl) hl.le)) (by positivity)

end TriangleSimplicity.Band
