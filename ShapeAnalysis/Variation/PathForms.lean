import ShapeAnalysis.Variation.Reduced
import ShapeAnalysis.Variation.Pencil

/-! Realization of the fixed-mass pencil for all inverse affine motions. -/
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

def perturbedGradient : zeroGraph Ω →L[ℝ] EuclideanGradL2 Ω :=
  (action Ω A).comp (gradZero Ω)

def quadratic : Form (zeroGraph Ω) :=
  @squareForm (zeroGraph Ω) (EuclideanGradL2 Ω) _ _ _ _ (perturbedGradient Ω A)

def mixed : Form (zeroGraph Ω) :=
  (innerSL ℝ : EuclideanGradL2 Ω →L[ℝ] EuclideanGradL2 Ω →L[ℝ] ℝ).bilinearComp
    (perturbedGradient Ω A) (gradZero Ω)

def linearTerm : Form (zeroGraph Ω) := mixed Ω A + (mixed Ω A).flip

theorem linearTerm_symm (x y : zeroGraph Ω) : linearTerm Ω A x y = linearTerm Ω A y x :=
  add_comm (mixed Ω A x y) (mixed Ω A y x)

theorem linearTerm_apply (x y : zeroGraph Ω) : linearTerm Ω A x y =
    inner ℝ (action Ω A (gradZero Ω x)) (gradZero Ω y) +
    inner ℝ (action Ω A (gradZero Ω y)) (gradZero Ω x) := rfl

theorem quadratic_apply (x y : zeroGraph Ω) : quadratic Ω A x y =
    inner ℝ (action Ω A (gradZero Ω x)) (action Ω A (gradZero Ω y)) := rfl

abbrev movingForm := Pencil.energy (energyForm Ω) (linearTerm Ω A) (quadratic Ω A)

theorem moving_apply (t : ℝ) (x y : zeroGraph Ω) : movingForm Ω A t x y =
    inner ℝ (transform Ω A t (gradZero Ω x)) (transform Ω A t (gradZero Ω y)) := by
  change inner ℝ (gradZero Ω x) (gradZero Ω y) + t * linearTerm Ω A x y +
    t^2 * quadratic Ω A x y = _
  simp only [linearTerm_apply,quadratic_apply,transform,add_apply,ContinuousLinearMap.id_apply,
    smul_apply,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (gradZero Ω x) (action Ω A (gradZero Ω y))]
  ring

theorem moving_symm (t : ℝ) (x y : zeroGraph Ω) :
    movingForm Ω A t x y = movingForm Ω A t y x := by
  rw [moving_apply,moving_apply,real_inner_comm]

private theorem polar {V H G : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : V →ₗ[ℝ] H) (R : V →ₗ[ℝ] G) {c : ℝ} (h : ∀ x, ‖L x‖^2 = c * ‖R x‖^2)
    (x y : V) : inner ℝ (L x) (L y) = c * inner ℝ (R x) (R y) := by
  have he := h (x+y)
  rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,h x,h y] at he
  linarith only [he]

/-- Pull back an actual eigenvector at the specified index. -/
theorem realized (h : |t| * ‖A‖ < 1) :
    ∃ x : zeroGraph Ω, x ≠ 0 ∧ ∀ y, movingForm Ω A t x y = eigen Ω A k t * massForm Ω x y := by
  let D := domain Ω A t
  obtain ⟨T,c,hc,hT⟩ := scaled Ω A h
  obtain ⟨v,hv⟩ := unitMode_exists D k
  let x := T.symm v
  have hx : T x = v := T.apply_symm_apply _
  refine ⟨x,?_,fun y => ?_⟩
  · intro e
    have hn := hv.unit
    rw [← hx,e,map_zero,map_zero,norm_zero] at hn
    exact zero_ne_one hn
  · have hm : inner ℝ (valueZero D (T x)) (valueZero D (T y)) = c * massForm Ω x y :=
      polar ((valueZero D).toLinearMap.comp T.toLinearMap)
        (valueZero Ω).toLinearMap (fun w => (hT w).1) x y
    have hg : inner ℝ (gradZero D (T x)) (gradZero D (T y)) = c * movingForm Ω A t x y := by
      rw [moving_apply]
      exact polar ((gradZero D).toLinearMap.comp T.toLinearMap)
        ((transform Ω A t).toLinearMap.comp (gradZero Ω).toLinearMap) (fun w => (hT w).2) x y
    rw [hx] at hm hg
    rw [hv.equation,hm,mul_left_comm] at hg
    exact (mul_left_cancel₀ hc.ne' hg).symm

end Motion
end ShapeAnalysis.SpecGeo
