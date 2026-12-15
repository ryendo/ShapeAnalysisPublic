import ShapeAnalysis.Numerics.FEM.Bubble
import ShapeAnalysis.Numerics.FEM.Flux

/-! The first Dirichlet level from a positive classical solution with zero boundary values. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev MeasureTheory Filter Set
open scoped ContDiff
namespace ShapeAnalysis.FEM

variable {Ω : EuclideanDomain 2} {l : ℝ}

private theorem grad_pair {p : Plane → ℝ} {D : Fin 2 → Plane → ℝ}
    (hD : ∀ i x, fderiv ℝ p x (axis i) = D i x) (x : Plane) (g : Plane →L[ℝ] ℝ) :
    inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ p x))
      ((InnerProductSpace.toDual ℝ Plane).symm g) =
      D 0 x * g (axis 0) + D 1 x * g (axis 1) := by
  have h (p : Plane →L[ℝ] ℝ) (i) : (InnerProductSpace.toDual ℝ Plane).symm p i = p (axis i) := by
    rw [← InnerProductSpace.toDual_symm_apply]
    unfold axis
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply, h, hD]

/-- Weak Dirichlet equation for a realized classical solution, including nodal modes. -/
theorem weak_of_classical {p : Plane → ℝ} {D : Fin 2 → Plane → ℝ}
    (reg : ∀ i, ContDiff ℝ ∞ (D i))
    (hD : ∀ i x, fderiv ℝ p x (axis i) = D i x)
    (lap : ∀ x ∈ (Ω.carrier : Set Plane),
      fderiv ℝ (D 0) x (axis 0) + fderiv ℝ (D 1) x (axis 1) = -l * p x)
    {u : zeroGraph Ω} (hv : ⇑(valueZero Ω u) =ᵐ[Ω.measure] p)
    (hg : ⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ p x)) (w : zeroGraph Ω) :
    inner ℝ (gradZero Ω u) (gradZero Ω w) = l * inner ℝ (valueZero Ω u) (valueZero Ω w) := by
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun v => inner ℝ (gradZero Ω u) (gradZero Ω v) =
      l * inner ℝ (valueZero Ω u) (valueZero Ω v)) w ?_ ?_
  · exact isClosed_eq (continuous_const.inner (gradZero Ω).continuous)
      (continuous_const.mul (continuous_const.inner (valueZero Ω).continuous))
  intro φ
  change inner ℝ (gradZero Ω u) (gradTest Ω φ) = l * inner ℝ (valueZero Ω u) (valTest Ω φ)
  let a (i : Fin 2) (x : Plane) := D i x * fderiv ℝ φ x (axis i)
  let b (i : Fin 2) (x : Plane) := fderiv ℝ (D i) x (axis i) * φ x
  have ia (i) : Integrable (a i) Ω.measure := int_cont Ω ((reg i).continuous.mul
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const))
  have ib (i) : Integrable (b i) Ω.measure := int_cont Ω
    ((((reg i).continuous_fderiv (by simp)).clm_apply continuous_const).mul φ.contDiff.continuous)
  have h (i) : (∫ x, a i x ∂Ω.measure) = -(∫ x, b i x ∂Ω.measure) :=
    ibp_plane (axis i) (reg i) φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [L2.inner_def, L2.inner_def]
  trans ∫ x, a 0 x + a 1 x ∂Ω.measure
  · apply integral_congr_ae
    filter_upwards [hg,Tent.grad_ae φ] with x hx hy
    rw [hx,hy]
    exact grad_pair hD x _
  rw [integral_add (ia 0) (ia 1), h, h, ← neg_add, ← integral_add (ib 0) (ib 1),
    ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv,valTest_ae Ω φ,ae_inside Ω] with x hx hy hz
  rw [hx,hy,Real.inner_apply]
  unfold b
  rw [← add_mul, lap x hz]
  ring

structure PositiveMode (Ω : EuclideanDomain 2) (l : ℝ) extends Bubble Ω where
  D : Fin 2 → Plane → ℝ
  regular (i) : ContDiff ℝ ∞ (D i)
  partial_eq (i x) : fderiv ℝ p x (axis i) = D i x
  equation (x) : x ∈ (Ω.carrier : Set Plane) →
    fderiv ℝ (D 0) x (axis 0) + fderiv ℝ (D 1) x (axis 1) = -l * p x

namespace PositiveMode
variable (m : PositiveMode Ω l)

def logGradient (i : Fin 2) : Flux Ω (axis i) where
  field x := m.D i x * (m.p x)⁻¹
  diff x := fderiv ℝ (m.D i) x (axis i) / m.p x - (m.D i x * (m.p x)⁻¹)^2
  smooth x hx := (m.regular i).contDiffAt.mul (m.smooth.contDiffAt.inv (m.pos x hx).ne')
  direction x hx := by
    have hd := ((m.regular i).differentiable (by simp) x).hasFDerivAt
    have hp := (m.smooth.differentiable (by simp) x).hasFDerivAt
    have h := hd.mul ((hasDerivAt_inv (m.pos x hx).ne').comp_hasFDerivAt x hp)
    rw [show fderiv ℝ (fun y => m.D i y * (m.p y)⁻¹) x = _ from h.fderiv]
    simp [m.partial_eq, div_eq_mul_inv]
    ring

include m in
theorem lower (hn : ∀ p : Plane →L[ℝ] ℝ, ‖p‖^2 = p (axis 0)^2 + p (axis 1)^2)
    (u : zeroGraph Ω) : l * ‖valueZero Ω u‖^2 ≤ ‖gradZero Ω u‖^2 := by
  refine lower_of_flux (m.logGradient 0) (m.logGradient 1) hn ?_ u
  intro x hx
  simp only [logGradient]
  have h := m.equation x hx
  have hp := m.pos x hx
  field_simp
  linarith only [congrArg (fun y => y * m.p x) h]

theorem weak {u : zeroGraph Ω} (hv : ⇑(valueZero Ω u) =ᵐ[Ω.measure] m.p)
    (hg : ⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ m.p x)) (w : zeroGraph Ω) :
    inner ℝ (gradZero Ω u) (gradZero Ω w) = l * inner ℝ (valueZero Ω u) (valueZero Ω w) :=
  weak_of_classical m.regular m.partial_eq m.equation hv hg w

theorem eigenfunction :
    ∃ u : zeroGraph Ω, ⇑(valueZero Ω u) =ᵐ[Ω.measure] m.p ∧ valueZero Ω u ≠ 0 ∧
      ∀ w, inner ℝ (gradZero Ω u) (gradZero Ω w) = l * inner ℝ (valueZero Ω u) (valueZero Ω w) := by
  obtain ⟨u,hv,hg⟩ := m.toBubble.realization (q := 1) contDiff_const
  rw [mul_one] at hv hg
  refine ⟨u,hv,?_,m.weak hv hg⟩
  intro h
  rw [h] at hv
  have : (ae Ω.measure).NeBot := ae_restrict_neBot.mpr
    (Ω.carrier.isOpen.measure_pos volume Ω.nonempty_carrier).ne'
  obtain ⟨x,hx,he⟩ := ((ae_inside Ω).and (hv.symm.trans (Lp.coeFn_zero ℝ 2 Ω.measure))).exists
  exact (m.pos x hx).ne' he

include m in
theorem first (hn : ∀ p : Plane →L[ℝ] ℝ, ‖p‖^2 = p (axis 0)^2 + p (axis 1)^2) :
    SpecGeo.level Ω 1 = l := by
  apply le_antisymm
  · obtain ⟨u,_,hu,he⟩ := m.eigenfunction
    have hu' : u ≠ 0 := fun h => hu (by rw [h,map_zero])
    have hf : Function.Injective (LinearMap.toSpanSingleton ℝ _ u) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      exact (smul_eq_zero.mp (show x • u = 0 from hx)).resolve_right hu'
    refine SpecGeo.upper_of_injection Ω _ hf (by simp) ?_
    intro c hc
    have h := he u
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    rw [SpecGeo.Pullback.quotient, LinearMap.toSpanSingleton_apply, map_smul, map_smul,
      norm_smul, norm_smul, mul_pow, mul_pow, h]
    have hp := norm_pos_iff.mpr hu
    have hc' := norm_pos_iff.mpr hc
    exact le_of_eq (by field_simp)
  obtain ⟨u,hu,_⟩ := SpecGeo.exists_oriented Ω 0
  simpa [hu.unit, hu.energy] using m.lower hn u

end PositiveMode
end ShapeAnalysis.FEM
