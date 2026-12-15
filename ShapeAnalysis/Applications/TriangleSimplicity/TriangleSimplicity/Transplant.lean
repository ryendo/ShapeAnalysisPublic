import TriangleSimplicity.EquiTrial

/-! A mass isometry with the exact energy formula on the entire Dirichlet space. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open SpecGeo.Pullback
open Collapse (V)

private theorem extend_both {T : Triangle} (e : Plane ≃ᴬ[ℝ] Plane)
    (hf : e ⁻¹' (Ω.carrier : Set Plane) ⊆ (Triangle.domain T).carrier)
    (hg : e.symm ⁻¹' ((Triangle.domain T).carrier : Set Plane) ⊆ Ω.carrier) :
    ∃ f : V E →L[ℝ] V T, Function.Bijective f ∧ ∀ φ, f (trialMap Ω φ) =
      trialMap (Triangle.domain T) (SpecGeo.Pullback.test e hf φ) := by
  obtain ⟨f,ef⟩ := SpecGeo.Pullback.extend e hf
    (norm_nonneg e.toContinuousAffineMap.contLinear) e.toContinuousAffineMap.contLinear.le_opNorm
  obtain ⟨g,eg⟩ := SpecGeo.Pullback.extend e.symm hg
    (norm_nonneg e.symm.toContinuousAffineMap.contLinear)
    e.symm.toContinuousAffineMap.contLinear.le_opNorm
  have l (u : V E) : g (f u) = u := by
    refine (dense Ω).induction_on (p := fun u => g (f u) = u) u
      (isClosed_eq (g.continuous.comp f.continuous) continuous_id) ?_
    intro φ
    rw [ef,eg]
    congr 1
    ext v
    change φ (e (e.symm v)) = φ v
    rw [e.apply_symm_apply]
  have r (u : V T) : f (g u) = u := by
    refine (dense (Triangle.domain T)).induction_on (p := fun u => f (g u) = u) u
      (isClosed_eq (f.continuous.comp g.continuous) continuous_id) ?_
    intro φ
    rw [eg,ef]
    congr 1
    ext v
    change φ (e.symm (e v)) = φ v
    rw [e.symm_apply_apply]
  exact ⟨f,⟨Function.LeftInverse.injective l,fun u => ⟨g u,r u⟩⟩,ef⟩

theorem transplant {T : Triangle} {x y : ℝ} (c : AtApex T x y) (hy : 0 < y)
    (d : Direction x y) :
    ∃ f : V E ≃ₗ[ℝ] V T, (∀ u, Collapse.mass (f u) = Collapse.mass u) ∧
      ∀ u, Collapse.energy (f u) = Doublet.scale x y *
        (Collapse.energy u + Doublet.strain x y * bend d.a d.b u) := by
  let e := toEqui x y hy
  have h : e '' region T = region E := maps c hy
  have hf : e ⁻¹' (Ω.carrier : Set Plane) ⊆ (Triangle.domain T).carrier := by
    change e ⁻¹' region E ⊆ region T
    rw [← h,Set.preimage_image_eq _ e.injective]
  have hg : e.symm ⁻¹' ((Triangle.domain T).carrier : Set Plane) ⊆ Ω.carrier := by
    intro v hv
    change v ∈ region E
    rw [← h]
    exact ⟨e.symm v,hv,e.apply_symm_apply v⟩
  obtain ⟨f,bij,ef⟩ := extend_both e hf hg
  let s := (√(jac e))⁻¹
  have hj := jac_pos e
  have hs : 0 < s := by unfold s; positivity
  have eq : s^2 * jac e = 1 := by unfold s; rw [inv_pow,sq_sqrt hj.le,inv_mul_cancel₀ hj.ne']
  let g := s • f.toLinearMap
  have bij' : Function.Bijective g := by
    constructor
    · intro u v h
      exact bij.1 (smul_right_injective _ hs.ne' h)
    · intro v
      obtain ⟨u,hu⟩ := bij.2 (s⁻¹ • v)
      exact ⟨u,show s • f u = v by rw [hu,smul_inv_smul₀ hs.ne']⟩
  refine ⟨LinearEquiv.ofBijective g bij',?_,?_⟩
  · intro u
    change Collapse.mass (s • f u) = _
    have a : Collapse.mass (f u) = jac e * Collapse.mass u := by
      refine (dense Ω).induction_on
        (p := fun u => Collapse.mass (f u) = jac e * Collapse.mass u) u ?_ ?_
      · unfold Collapse.mass
        exact isClosed_eq (((valueZero _).continuous.comp f.continuous).norm.pow 2)
          (continuous_const.mul ((valueZero _).continuous.norm.pow 2))
      intro φ
      rw [ef]
      exact SpecGeo.Pullback.mass e hf φ
    rw [Collapse.mass,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos hs,
      ← Collapse.mass,a,← mul_assoc,eq,one_mul]
  intro u
  change Collapse.energy (s • f u) = _
  have a : Collapse.energy (f u) = jac e * (Doublet.scale x y *
      (Collapse.energy u + Doublet.strain x y * bend d.a d.b u)) := by
    refine (dense Ω).induction_on (p := fun u => Collapse.energy (f u) = jac e *
      (Doublet.scale x y * (Collapse.energy u + Doublet.strain x y * bend d.a d.b u))) u ?_ ?_
    · unfold Collapse.energy
      exact isClosed_eq (((gradZero _).continuous.comp f.continuous).norm.pow 2)
        (continuous_const.mul (continuous_const.mul (((gradZero _).continuous.norm.pow 2).add
          (continuous_const.mul (bend_cont _ _)))))
    intro φ
    rw [ef]
    exact energy_test hy d hf φ
  rw [Collapse.energy,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos hs,
    ← Collapse.energy,a,← mul_assoc,eq,one_mul]

end TriangleSimplicity.Equi
