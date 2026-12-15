import ShapeAnalysis.Schrodinger.WaterForceLimit
import ShapeAnalysis.Schrodinger.DegreeBounds
import Intval2Lean.Interval

/-! Separate the forbidden angles by radial forces on the two hydrogens.
The endpoint computations use only trigonometry and rational intervals.
Neither equal OH lengths nor spectroscopic inputs are used. -/
noncomputable section
open Set Real Intval2Lean Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

/-- Rational enclosures for twice one minus the cosine at the endpoints. -/
private theorem chord104 :
    (Box.mk (248384/100000) (248386/100000)).Holds (2*(1-cos (104*π/180))) := by
  have he := cos_degrees_box (t := 104) (l := 0.0814484) (u := 0.0814489)
    (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Box.Holds]
  constructor <;> linarith only [he.1,he.2]

private theorem chord105 :
    (Box.mk (251762/100000) (251764/100000)).Holds (2*(1-cos (105*π/180))) := by
  have he := cos_degrees_box (t := 105) (l := 0.0872662) (u := 0.0872667)
    (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Box.Holds]
  constructor <;> linarith only [he.1,he.2]

theorem threshold104 : (2*0.31725)^2 * (2*(1-cos (104*π/180))) < 1 := by
  have h : (Box.mk ((2*31725/100000)^2) ((2*31725/100000)^2)).Holds
      ((2*0.31725)^2) := by norm_num [Box.Holds]
  have k : (Box.mk (9999/10000) (99999/100000)).Holds
      ((2*0.31725)^2 * (2*(1-cos (104*π/180)))) :=
    Box.holds_mul h chord104 (by decide +kernel)
  exact k.2.trans_lt (by norm_num)

theorem threshold105 : 1 < (2*0.31512)^2 * (2*(1-cos (105*π/180))) := by
  have h : (Box.mk ((2*31512/100000)^2) ((2*31512/100000)^2)).Holds
      ((2*0.31512)^2) := by norm_num [Box.Holds]
  have k : (Box.mk (1000001/1000000) (10001/10000)).Holds
      ((2*0.31512)^2 * (2*(1-cos (105*π/180)))) :=
    Box.holds_mul h chord105 (by decide +kernel)
  exact lt_of_lt_of_le (by norm_num) k.1

variable {x : Space}

theorem cosine_law (x : Space) :
    hh x ^ 2 = (x 0)^2+(x 1)^2-2*x 0*x 1*angleCos x := by
  rw [hh_sq,angleCos,show x 2*π/180 = 2*(x 2*π/360) by ring,cos_two_mul']
  linarith only [congrArg (fun z => x 0*x 1*z) (sin_sq_add_cos_sq (x 2*π/360))]

private theorem radial_identity (hx : x ∈ shapes) :
    2*hh x*push x = x 1 + x 1*((x 1)^2-(x 0)^2)/(hh x)^2 := by
  have hp := hh_pos hx
  unfold push
  field_simp
  linarith only [congrArg (fun z => x 1*z) (cosine_law x)]

/-- On the low-angle side the longer bond has a large nuclear force. -/
theorem push_long (hx : x ∈ shapes) (ho : x 0 ≤ x 1) (ha : bondAngle x ≤ 104) :
    0.31725 < push x := by
  rw [bondAngle_eq hx] at ha
  have h0 := hx.1
  have h1 := hx.2.1
  have hd := hh_pos hx
  have hc : cos (104*π/180) ≤ angleCos x := by
    apply cos_le_cos_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg hx.2.2.1.1 pi_pos.le) (by norm_num)
    · linarith [pi_pos]
    · linarith only [mul_le_mul_of_nonneg_right ha pi_pos.le]
  have hn : cos (104*π/180) ≤ 0 := by
    have h := chord104.1
    norm_num at h
    linarith
  have hsq : (hh x)^2 ≤ (2*(1-cos (104*π/180)))*(x 1)^2 := by
    rw [cosine_law]
    linarith only [pow_le_pow_left₀ h0.le ho 2,
      mul_le_mul_of_nonneg_left hc (mul_pos h0 h1).le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right ho hn) h1.le]
  have hb : 2*0.31725*hh x < x 1 := by
    have hs := (mul_le_mul_of_nonneg_left hsq (sq_nonneg (2*0.31725))).trans_lt
      (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left (sq_pos_of_pos h1) threshold104)
    by_contra! he
    linarith only [hs,pow_le_pow_left₀ h1.le he 2]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*hh x by positivity)
  rw [radial_identity hx]
  have hz := sub_nonneg.mpr (pow_le_pow_left₀ h0.le ho 2)
  exact (show 2*hh x*0.31725 < x 1 by linarith only [hb]).trans_le
    (le_add_of_nonneg_right (by positivity))

/-- On the high-angle side the shorter bond has a small nuclear force. -/
theorem push_short (hx : x ∈ shapes) (ho : x 1 ≤ x 0) (ha : 105 ≤ bondAngle x) :
    push x < 0.31512 := by
  rw [bondAngle_eq hx] at ha
  have h0 := hx.1
  have h1 := hx.2.1
  have hd := hh_pos hx
  have hc : angleCos x ≤ cos (105*π/180) := by
    apply cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · linarith only [mul_le_mul_of_nonneg_right hx.2.2.1.2 pi_pos.le]
    · linarith only [mul_le_mul_of_nonneg_right ha pi_pos.le]
  have hn : cos (105*π/180) ≤ 0 := by
    have h := chord105.1
    norm_num at h
    linarith
  have hsq : (2*(1-cos (105*π/180)))*(x 1)^2 ≤ (hh x)^2 := by
    rw [cosine_law]
    linarith only [pow_le_pow_left₀ h1.le ho 2,
      mul_le_mul_of_nonneg_left hc (mul_pos h0 h1).le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right ho hn) h1.le]
  have hb : x 1 < 2*0.31512*hh x := by
    have hs := (mul_le_mul_of_nonneg_left hsq (sq_nonneg (2*0.31512)))
    have ht := mul_lt_mul_of_pos_right threshold105 (sq_pos_of_pos h1)
    by_contra! he
    linarith only [hs,ht,pow_le_pow_left₀ (by positivity) he 2]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*hh x by positivity)
  rw [radial_identity hx]
  have hz := sub_nonpos.mpr (pow_le_pow_left₀ h1.le ho 2)
  exact lt_of_le_of_lt (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le hz) (sq_nonneg _)))
      (by linarith only [hb])

end ShapeAnalysis.Schrodinger.Water
