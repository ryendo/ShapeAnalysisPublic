import ShapeAnalysis.Inverse.Validated
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Lipschitz boundary charts and global changes of variables by small displacements. -/
open Set Metric
open scoped NNReal
namespace ShapeAnalysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A boundary graph in orthogonal coordinates, centered at the point p. -/
structure BoundaryChart (U : Set E) (p : E) where
  normal : E
  unit : ‖normal‖ = 1
  radius : ℝ
  positive : 0 < radius
  graph : E → ℝ
  origin : graph 0 = 0
  K : ℝ≥0
  lip : LipschitzWith K graph
  localGraph : ∀ x ∈ ball p radius, x ∈ U ↔
    graph (x-p - inner ℝ normal (x-p) • normal) < inner ℝ normal (x-p)

def LipschitzDomain (U : Set E) : Prop :=
  IsOpen U ∧ ∀ p ∈ frontier U, Nonempty (BoundaryChart U p)

theorem BoundaryChart.interior_cone {U : Set E} {p x : E} (C : BoundaryChart U p)
    (hx : x ∈ ball p C.radius)
    (h : (C.K : ℝ) * ‖x-p - inner ℝ C.normal (x-p) • C.normal‖ <
      inner ℝ C.normal (x-p)) : x ∈ U := by
  apply (C.localGraph x hx).mpr
  let v := x-p - inner ℝ C.normal (x-p) • C.normal
  have ht := C.lip.dist_le_mul v 0
  rw [C.origin,dist_zero_right,dist_zero_right,Real.norm_eq_abs] at ht
  exact ((le_abs_self _).trans ht).trans_lt h

end ShapeAnalysis

namespace ShapeAnalysis.Deformation
open Function
variable {E : Type*} [NormedAddCommGroup E]
  {g : E → E} {q : ℝ≥0}

theorem lower (hg : LipschitzWith q g) (x y : E) :
    (1 - (q:ℝ)) * dist x y ≤ dist (x + g x) (y + g y) := by
  have e := hg.dist_le_mul x y
  rw [dist_eq_norm,dist_eq_norm] at e
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm]
  have h := norm_add_le (x - y + (g x - g y)) (-(g x - g y))
  rw [add_neg_cancel_right,norm_neg] at h
  linarith

/-- A global bi-Lipschitz deformation. The displacement can be nonlinear. -/
theorem homeomorphism [CompleteSpace E] (hq : q < 1) (hg : LipschitzWith q g) :
    ∃ e : E ≃ₜ E, (∀ x, e x = x + g x) ∧
      ∀ x y, dist (e.symm x) (e.symm y) ≤ dist x y / (1 - (q:ℝ)) := by
  have hq' : 0 < 1 - (q : ℝ) := sub_pos.mpr (by exact_mod_cast hq)
  let f := fun x => x + g x
  have hi : Injective f := by
    intro x y he
    have h : (1 - (q:ℝ)) * dist x y ≤ dist (f x) (f y) := lower hg x y
    rw [he,dist_self] at h
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h hq')
  have hs : Surjective f := by
    intro y
    let t := fun x => y - g x
    have ht : ContractingWith q t := by
      refine ⟨hq,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      simpa [t,dist_eq_norm, norm_sub_rev] using hg.dist_le_mul x z
    refine ⟨ContractingWith.fixedPoint t ht,?_⟩
    exact (eq_sub_iff_add_eq.mp (ContractingWith.fixedPoint_isFixedPt ht).symm)
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  have hb (x y) : dist (e.symm x) (e.symm y) ≤ dist x y / (1 - (q:ℝ)) := by
    rw [le_div_iff₀ hq',mul_comm]
    have he : (1 - (q:ℝ)) * dist (e.symm x) (e.symm y) ≤ dist (e (e.symm x)) (e (e.symm y)) :=
      lower hg _ _
    simpa using he
  have hl : LipschitzWith ⟨(1 - (q:ℝ))⁻¹,by positivity⟩ e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hb x y
    rw [div_eq_inv_mul] at h
    exact h
  exact ⟨⟨e,continuous_id.add hg.continuous,hl.continuous⟩,fun _ => rfl,hb⟩

end ShapeAnalysis.Deformation
