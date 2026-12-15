import ShapeAnalysis.Variation.Defect

/-! A finite-step bound on the change of eigenfunction, with fixed overlap. -/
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

def WeakMode (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex)
    (t : ℝ) (x : zeroGraph Ω) : Prop :=
  ∀ y, movingForm Ω A t x y = eigen Ω A k t * massForm Ω x y

theorem reduced_identity (hu : UnitMode Ω k u) {x : zeroGraph Ω} (hx : WeakMode Ω A k t x) :
    reduced u (level Ω k) (x - massForm Ω u x • u) = -(defect Ω A k t x) := by
  ext y
  have he : energyForm Ω u y = level Ω k * massForm Ω u y := hu.equation y
  have hm : massForm Ω u u = 1 := by rw [mass_sq,hu.unit,one_pow]
  simp only [reduced_apply,defect,neg_apply,map_sub,map_smul,sub_apply,smul_apply,
    smul_eq_mul,hm,he,hx y]
  ring

variable (iso : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u)
  (gap : RelativeGap (level Ω k) a b κ) (hs : 6*|t| * ‖A‖ ≤ κ)
  (ht : 2 * speed (level Ω k) ‖A‖ * |t| ≤ stability (level Ω k) κ)
include iso hu gap hs ht

theorem response (x : zeroGraph Ω) (hx : WeakMode Ω A k t x) :
    ‖x - massForm Ω u x • u‖ ≤
      2 * (speed (level Ω k) ‖A‖ / stability (level Ω k) κ) * |t| * ‖massForm Ω u x • u‖ := by
  have hl := level_pos Ω k
  have hc := stability_pos hl gap.pos
  have hd : ‖defect Ω A k t x‖ ≤ speed (level Ω k) ‖A‖ * |t| * ‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by unfold speed; positivity)
    intro y
    rw [Real.norm_eq_abs]
    exact defect_bound iso hu gap hs x y
  let v := massForm Ω u x • u
  have hb := reduced_bound iso hu gap (x-v)
  rw [show v = massForm Ω u x • u from rfl,reduced_identity hu hx,norm_neg] at hb
  have he := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x v)
    (show 0 ≤ speed (level Ω k) ‖A‖ * |t| by unfold speed; positivity)
  apply le_of_mul_le_mul_left _ hc
  rw [show stability (level Ω k) κ * (2 * (speed (level Ω k) ‖A‖ / stability (level Ω k) κ) *
    |t| * ‖massForm Ω u x • u‖) = 2 * speed (level Ω k) ‖A‖ * |t| * ‖v‖ by
      unfold v; field_simp]
  unfold v at he ⊢
  have h := mul_le_mul_of_nonneg_right ht (norm_nonneg (x-massForm Ω u x • u))
  linarith only [h,hb,hd,he]

theorem nearby :
    ∃ z : zeroGraph Ω, WeakMode Ω A k t z ∧ massForm Ω u z = 1 ∧
      ‖z-u‖ ≤ 2 * (speed (level Ω k) ‖A‖ / stability (level Ω k) κ) * |t| * ‖u‖ := by
  obtain ⟨x,hn,hx⟩ := realized Ω A k (t := t) (by linarith [gap.small])
  let r := massForm Ω u x
  have hr : r ≠ 0 := by
    intro h
    have hb := response iso hu gap hs ht x hx
    rw [show massForm Ω u x = 0 from h,zero_smul,sub_zero,norm_zero,mul_zero] at hb
    exact hn (norm_le_zero_iff.mp hb)
  let z := r⁻¹ • x
  have hz : WeakMode Ω A k t z := by
    intro y
    unfold z
    rw [map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,hx,mul_left_comm]
  have hm : massForm Ω u z = 1 := by
    unfold z
    rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hr
  have hb := response iso hu gap hs ht z hz
  rw [hm,one_smul] at hb
  exact ⟨z,hz,hm,hb⟩

omit iso gap hs ht in
theorem remainder_identity (hw : Corrector A k u w) {z : zeroGraph Ω}
    (hz : WeakMode Ω A k t z) (hm : massForm Ω u z = 1) :
    eigen Ω A k t - level Ω k - t*linearTerm Ω A u u - t^2*(curvature A u w/2) =
    t * defect Ω A k t (z-u) w + t^3 * quadratic Ω A u w + t^2 * quadratic Ω A (z-u) u := by
  have hh := reduced_identity hu hz
  rw [hm,one_smul] at hh
  have h₁ := congrArg (fun L : zeroGraph Ω →L[ℝ] ℝ => L w) hh
  have h₂ := congrArg (fun L : zeroGraph Ω →L[ℝ] ℝ => L (z-u)) hw.2
  have ho : massForm Ω u (z-u) = 0 := by
    rw [map_sub,hm,mass_sq,hu.unit,one_pow,sub_self]
  change reduced u (level Ω k) (z-u) w = -defect Ω A k t z w at h₁
  change reduced u (level Ω k) w (z-u) =
    -(linearTerm Ω A u (z-u) - linearTerm Ω A u u * massForm Ω u (z-u)) at h₂
  rw [ho,mul_zero,sub_zero,reduced_symm u w (z-u),h₁,neg_inj] at h₂
  have h₃ : defect Ω A k t z u = 0 := by
    have he : energyForm Ω u z = level Ω k * massForm Ω u z := hu.equation z
    change movingForm Ω A t z u - energyForm Ω z u -
      (eigen Ω A k t - level Ω k)*massForm Ω z u = 0
    rw [hz u,energy_symm z,he,mass_symm z]; ring
  rw [defect_apply,mass_symm z,hm,linearTerm_symm Ω A z] at h₃
  rw [map_sub,sub_apply,defect_apply (x := u),hw.1,map_sub,sub_apply,curvature,
    linearTerm_symm Ω A w]
  rw [map_sub] at h₂
  linear_combination -t * h₂ - h₃

end Motion
end ShapeAnalysis.SpecGeo
