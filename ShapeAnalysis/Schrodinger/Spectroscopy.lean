import ShapeAnalysis.Schrodinger.DegreeBounds
import Intval2Lean.Interval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Spectroscopic reconstruction for symmetric H₂¹⁶O. The data are
rotational constants, empirical vibration-rotation corrections and isotope
masses. This inversion makes no assertion about an electronic minimum.

J. Chem. Phys. 122, 214305 (2005), Table V, column 1.
https://doi.org/10.1063/1.1924506
The masses are the NIST relative atomic masses of ¹H and ¹⁶O. -/

noncomputable section
open Real Set
namespace ShapeAnalysis.Schrodinger.Water.Spectroscopy

def mH : ℝ := 1.00782503223
def mO : ℝ := 15.99491461957
def Aeq : ℝ := 835783.3 - 14960
def Beq : ℝ := 435044.5 - (-2248)
def K : ℝ := 505379

def radians (t : ℝ) := t * π / 180

/-- Oxygen at the origin and hydrogen atoms at (±x,z).
The first moment uses the displaced center of mass. -/
def momentA (m M z : ℝ) :=
  let s := 2*m*z/(M+2*m)
  M*s^2 + 2*m*(z-s)^2

def momentB (m x : ℝ) := 2*m*x^2

/-- Distances in angstroms, angles in degrees and constants in MHz. -/
def Fits (m M A B t : ℝ) : Prop :=
  t ∈ Icc 0 180 ∧ ∃ r > 0,
    A * momentA m M (r * cos (radians t / 2)) = K ∧
    B * momentB m (r * sin (radians t / 2)) = K

def ratio (m M A B : ℝ) :=
  (B * (M+2*m) - A*M) / (B * (M+2*m) + A*M)

def angle (m M A B : ℝ) := arccos (ratio m M A B) * 180 / π

variable {m M A B t : ℝ}

private theorem moments (hm : 0 < m) (hM : 0 < M) (r t : ℝ) :
    momentA m M (r * cos (radians t / 2)) =
      m * M * r^2 * (1 + cos (radians t)) / (M + 2*m) ∧
    momentB m (r * sin (radians t / 2)) =
      m * r^2 * (1 - cos (radians t)) := by
  have hc := Real.cos_two_mul (radians t / 2)
  have hs := Real.sin_sq_eq_half_sub (radians t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc hs
  constructor
  · unfold momentA
    dsimp only
    rw [hc]
    field_simp
    ring
  · rw [momentB,mul_pow,hs]
    ring

theorem ratio_range (hm : 0 < m) (hM : 0 < M) (ha : 0 < A) (hb : 0 < B) :
    ratio m M A B ∈ Ioo (-1) 1 := by
  unfold ratio
  rw [mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [mul_pos ha hM,mul_pos hb (by positivity : 0 < M+2*m)]

theorem solution (hm : 0 < m) (hM : 0 < M) (ha : 0 < A) (hb : 0 < B) :
    Fits m M A B t ↔ t = angle m M A B := by
  obtain ⟨hl,hu⟩ := ratio_range hm hM ha hb
  have hp := pi_pos
  constructor
  · rintro ⟨⟨ht,ht'⟩,r,hr,e1,e2⟩
    rw [(moments hm hM r t).1] at e1
    rw [(moments hm hM r t).2] at e2
    have he : cos (radians t) = ratio m M A B := by
      rw [ratio,eq_div_iff (by positivity)]
      apply mul_left_cancel₀ (show m*r^2 ≠ 0 by positivity)
      have hh := e1.trans e2.symm
      rw [← mul_div_assoc,div_eq_iff (by positivity)] at hh
      linear_combination hh
    have ht0 : 0 ≤ radians t := by unfold radians; positivity
    have htπ : radians t ≤ π := by unfold radians; nlinarith
    rw [angle,← he,arccos_cos ht0 htπ,radians]
    field_simp
  · rintro rfl
    let q := ratio m M A B
    let r := √(K / (B*m*(1-q)))
    have hh : 0 < 1-q := sub_pos.mpr hu
    have hk : 0 < K := by norm_num [K]
    have hr : 0 < r := by unfold r; positivity
    have he : cos (radians (angle m M A B)) = q := by
      have h : radians (angle m M A B) = arccos q := by
        unfold radians angle q
        field_simp
      rw [h]
      exact cos_arccos hl.le hu.le
    have hv : B * (m * r^2 * (1-q)) = K := by
      rw [show r^2 = K / (B*m*(1-q)) from Real.sq_sqrt (by positivity)]
      field_simp
    refine ⟨⟨?_,?_⟩,r,hr,?_,?_⟩
    · exact div_nonneg (mul_nonneg (arccos_nonneg _) (by norm_num)) hp.le
    · rw [angle,div_le_iff₀ hp]
      linarith [arccos_le_pi (ratio m M A B)]
    · rw [(moments hm hM _ _).1,he,← hv]
      unfold q ratio
      field_simp
      ring
    · rw [(moments hm hM _ _).2,he,hv]

private theorem cos_box {l u t : ℝ}
    (hl : l ≤ (t-90)*π/540) (hu : (t-90)*π/540 ≤ u)
    (hl' : 0 ≤ l) (hu' : u ≤ 1) (hp : 0 ≤ l-u^3/6) :
    let a := l-u^3/6
    let b := u-l^3/6+u^5/100;
    -(3*b-4*a^3) ≤ cos (radians t) ∧ cos (radians t) ≤ -(3*a-4*b^3) :=
  cos_degrees_box hl hu hl' hu' hp

private theorem enclose {l u : ℝ} (h : ratio m M A B ∈ Ioo (-1) 1)
    (hl : 0 ≤ l) (hu : u ≤ 180) (hlm : l ≤ u)
    (h1 : ratio m M A B < cos (radians l))
    (h2 : cos (radians u) < ratio m M A B) :
    angle m M A B ∈ Ioo l u := by
  have hπ := pi_pos
  have he := cos_arccos h.1.le h.2.le
  have hl' : 0 ≤ radians l := by unfold radians; positivity
  have hu' : radians u ≤ π := by unfold radians; nlinarith
  have hle : radians l < arccos (ratio m M A B) := by
    by_contra! hc
    have hu0 : radians l ≤ π := by unfold radians; nlinarith
    have hb := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hu0 hc
    linarith
  have hue : arccos (ratio m M A B) < radians u := by
    by_contra! hc
    have hl0 : 0 ≤ radians u := by
      unfold radians
      exact div_nonneg
        (mul_nonneg (hl.trans hlm) hπ.le) (by norm_num)
    have hb := cos_le_cos_of_nonneg_of_le_pi hl0 (arccos_le_pi _) hc
    linarith
  unfold radians at hle hue
  rw [mem_Ioo,angle,lt_div_iff₀ hπ,div_lt_iff₀ hπ]
  constructor <;> linarith

/-- A point-data result. Only the decimal constants in Table V and the
atomic masses enter the inversion. The width concerns arithmetic. -/
theorem measured_angle :
    angle mH mO Aeq Beq ∈ Ioo 104.4828 104.4829 := by
  have hr : ratio mH mO Aeq Beq ∈ Ioo (-0.2500902) (-0.2500901) := by
    norm_num [ratio,mH,mO,Aeq,Beq]
  apply enclose (by constructor <;> linarith [hr.1,hr.2]) (by norm_num) (by norm_num) (by norm_num)
  · have hx := cos_box (t := 104.4828) (l := 0.08425749) (u := 0.08425753)
      (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
    apply hr.2.trans_le
    refine le_trans ?_ hx.1
    norm_num
  · have hx := cos_box (t := 104.4829) (l := 0.08425807) (u := 0.08425812)
      (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
    apply lt_of_le_of_lt _ hr.1
    refine hx.2.trans ?_
    norm_num

theorem measured_solution :
    ∃ t ∈ Ioo (104.4828:ℝ) 104.4829, Fits mH mO Aeq Beq t ∧
      ∀ s, Fits mH mO Aeq Beq s → s = t := by
  have h (x : ℝ) := solution (t := x) (by norm_num [mH] : 0 < mH) (by norm_num [mO] : 0 < mO)
    (by norm_num [Aeq] : 0 < Aeq) (by norm_num [Beq] : 0 < Beq)
  exact ⟨_,measured_angle,(h _).mpr rfl,fun s => (h s).mp⟩

open Intval2Lean

/-- Sensitivity test with independent input intervals. Their widths are
chosen for this test and carry no statistical interpretation. -/
theorem interval_angle
    (hm : (Box.mk (10078/10000) (10079/10000)).Holds m)
    (hM : (Box.mk (159949/10000) (159950/10000)).Holds M)
    (ha : (Box.mk 817000 825000).Holds A)
    (hb : (Box.mk 435000 440000).Holds B) :
    angle m M A B ∈ Ioo 104 105 := by
  have h2 : (Box.mk 2 2).Holds 2 := by norm_num [Box.Holds]
  have h3 : (Box.mk (20156/10000) (20158/10000)).Holds (2*m) :=
    Box.holds_mul h2 hm (by decide +kernel)
  have h4 : (Box.mk (180105/10000) (180108/10000)).Holds (M+2*m) :=
    Box.holds_add hM h3 (by decide +kernel)
  have h5 : (Box.mk 13067000 13196000).Holds (A*M) :=
    Box.holds_mul ha hM (by decide +kernel)
  have h6 : (Box.mk 7834500 7924800).Holds (B*(M+2*m)) :=
    Box.holds_mul hb h4 (by decide +kernel)
  norm_num [Box.Holds] at h5 h6
  have hr : ratio m M A B ∈ Ioo (-0.256) (-0.244) := by
    have hpos : 0 < B*(M+2*m)+A*M := by linarith
    rw [ratio,mem_Ioo,lt_div_iff₀ hpos,div_lt_iff₀ hpos]
    constructor <;> linarith
  apply enclose (by constructor <;> linarith [hr.1,hr.2]) (by norm_num) (by norm_num) (by norm_num)
  · have hx := cos_box (t := 104) (l := 0.08144) (u := 0.08146)
      (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
    refine hr.2.trans_le (le_trans ?_ hx.1)
    norm_num
  · have hx := cos_box (t := 105) (l := 0.08726) (u := 0.08727)
      (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_le_of_lt (hx.2.trans ?_) hr.1
    norm_num

/-- Omitting the vibration-rotation correction changes the conclusion.
This is a diagnostic inversion of the primed ground-state constants. -/
theorem without_vibrational_correction :
    angle mH mO 835783.3 435044.5 ∈ Ioo 105 106 := by
  have hr : ratio mH mO 835783.3 435044.5 ∈ Ioo (-0.261) (-0.260) := by
    norm_num [ratio,mH,mO]
  apply enclose (by constructor <;> linarith [hr.1,hr.2]) (by norm_num) (by norm_num) (by norm_num)
  · have hx := cos_box (t := 105) (l := 0.08726) (u := 0.08727)
      (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
    refine hr.2.trans_le (le_trans ?_ hx.1)
    norm_num
  · have hx := cos_box (t := 106) (l := 0.09308) (u := 0.09309)
      (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_le_of_lt (hx.2.trans ?_) hr.1
    norm_num

end ShapeAnalysis.Schrodinger.Water.Spectroscopy
