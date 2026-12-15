import ShapeAnalysis.Variation.Curvature

/-! Explicit control of the change in the weak equation and of the corrector. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

namespace Motion
variable (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex)
  {s t : ℝ}
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {Ω A k} {u w : zeroGraph Ω}

def speed (l r : ℝ) := (3+6*l)*r

def defect (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex) (t : ℝ) :=
  movingForm Ω A t - energyForm Ω - (eigen Ω A k t - level Ω k) • massForm Ω

theorem defect_apply (x y : zeroGraph Ω) :
    defect Ω A k t x y = t * linearTerm Ω A x y + t^2 * quadratic Ω A x y -
      (eigen Ω A k t - level Ω k)*massForm Ω x y := by
  change energyForm Ω x y + t*linearTerm Ω A x y + t^2*quadratic Ω A x y -
    energyForm Ω x y - (eigen Ω A k t - level Ω k)*massForm Ω x y = _
  ring

theorem mass_le (x : zeroGraph Ω) : ‖valueZero Ω x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Pullback.norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem gradient_le (x : zeroGraph Ω) : ‖gradZero Ω x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Pullback.norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem mass_bound (x y : zeroGraph Ω) :
    |massForm Ω x y| ≤ ‖x‖*‖y‖ :=
  (abs_real_inner_le_norm (valueZero Ω x) (valueZero Ω y)).trans
    (mul_le_mul (mass_le x) (mass_le y) (norm_nonneg _) (norm_nonneg _))

theorem quadratic_bound (x y : zeroGraph Ω) :
    |quadratic Ω A x y| ≤ ‖A‖^2 * ‖x‖ * ‖y‖ := by
  rw [quadratic_apply]
  have h (z : zeroGraph Ω) : ‖action Ω A (gradZero Ω z)‖ ≤ ‖A‖ * ‖z‖ :=
    (action_le Ω A _).trans (mul_le_mul_of_nonneg_left (gradient_le z) (norm_nonneg _))
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (h x) (h y) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem linear_bound (x y : zeroGraph Ω) :
    |linearTerm Ω A x y| ≤ 2 * ‖A‖ * ‖x‖ * ‖y‖ := by
  have h (v z : zeroGraph Ω) :
      |inner ℝ (action Ω A (gradZero Ω v)) (gradZero Ω z)| ≤ ‖A‖*‖v‖*‖z‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((action_le Ω A _).trans (mul_le_mul_of_nonneg_left (gradient_le v)
        (norm_nonneg _))) (gradient_le z) (norm_nonneg _) (by positivity))
  rw [linearTerm_apply]
  exact (abs_add_le _ _).trans ((add_le_add (h x y) (h y x)).trans_eq (by ring))

variable (iso : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u)
  (gap : RelativeGap (level Ω k) a b κ) (hs : 6*|t| * ‖A‖ ≤ κ)
include iso hu gap hs

theorem increment : |eigen Ω A k t - level Ω k| ≤ 6*level Ω k*(|t| * ‖A‖) := by
  have ha : |t| * ‖A‖ < 1 := by linarith [gap.small]
  have he := change Ω A ha.le
  obtain ⟨T,hT⟩ := transfer Ω A ha
  have hh := iso.energy_bound hu gap he (by linarith) T hT
  have hd := he.diagonal (gradZero Ω u)
  rw [hu.energy] at hd
  have hp := level_pos Ω k
  have hb : 2*level Ω k*(3*(|t| * ‖A‖))^2/κ ≤ 3*level Ω k*(|t| * ‖A‖) := by
    rw [div_le_iff₀ gap.pos]
    linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 3*level Ω k*(|t| * ‖A‖))]
  exact (abs_sub_le _ _ _).trans ((add_le_add (hh.trans hb) hd).trans_eq (by ring))

theorem defect_bound (x y : zeroGraph Ω) :
    |defect Ω A k t x y| ≤ speed (level Ω k) ‖A‖ * |t| * ‖x‖ * ‖y‖ := by
  have ha : |t| * ‖A‖ ≤ 1 := by linarith [gap.small]
  rw [defect_apply]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
  have h₁ := mul_le_mul_of_nonneg_left (linear_bound (A := A) x y) (abs_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left (quadratic_bound (A := A) x y) (sq_nonneg t)
  have h₃ := mul_le_mul (increment iso hu gap hs) (mass_bound x y) (abs_nonneg _)
    (by have := level_pos Ω k; positivity)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (show 0 ≤ |t| * ‖A‖ by positivity) ha) (show 0 ≤ ‖x‖ * ‖y‖ by positivity)
  rw [← sq,mul_pow,sq_abs] at h₄
  unfold speed
  linarith only [h₁,h₂,h₃,h₄]

omit hs in
theorem corrector_bound (hw : Corrector A k u w) :
    ‖w‖ ≤ speed (level Ω k) ‖A‖ / stability (level Ω k) κ * ‖u‖ := by
  have hl := level_pos Ω k
  have hh : |linearTerm Ω A u u| ≤ 2*‖A‖*level Ω k := by
    rw [linearTerm_apply,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ht := (abs_real_inner_le_norm _ (gradZero Ω u)).trans
      (mul_le_mul_of_nonneg_right (action_le Ω A (gradZero Ω u)) (norm_nonneg _))
    rw [mul_assoc,← sq,hu.energy] at ht
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [div_mul_eq_mul_div,le_div_iff₀ (stability_pos hl gap.pos),mul_comm]
  refine (reduced_bound iso hu gap _).trans ?_
  rw [hw.2,norm_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold speed; positivity)
  intro y
  rw [Real.norm_eq_abs,sub_apply,sub_apply,smul_apply,smul_apply,smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have ht := mul_le_mul hh (mass_bound u y) (abs_nonneg _) (by positivity)
  unfold speed
  linarith only [ht,linear_bound (A := A) u y,show 0 ≤ ‖A‖*‖u‖*‖y‖ by positivity,
    show 0 ≤ ‖A‖*level Ω k*‖u‖*‖y‖ by positivity]

end Motion
end ShapeAnalysis.SpecGeo
