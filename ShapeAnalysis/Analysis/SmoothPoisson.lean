import ShapeAnalysis.Analysis.TriangleHessian
import ShapeAnalysis.Analysis.ContinuousData
import ShapeAnalysis.Analysis.Poisson

/-! From pointwise second derivatives to the Poisson solution in the Dirichlet graph. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
variable {Ω : EuclideanDomain 2} {f : Plane → ℝ}

theorem continuous_load (Ω : EuclideanDomain 2) (hc : Continuous f) :
    ∃ g : EuclideanL2 Ω, ⇑g =ᵐ[Ω.measure] f := by
  let u : C(ClosedDomain.Points Ω,ℝ) := ⟨fun x => f x,hc.comp continuous_subtype_val⟩
  exact ⟨ClosedDomain.toL2 Ω u,ClosedDomain.agrees Ω u f fun _ => rfl⟩

theorem load_norm {g : EuclideanL2 Ω} (hg : ⇑g =ᵐ[Ω.measure] f) :
    ‖g‖^2 = ∫ x, (f x)^2 ∂Ω.measure := by
  simpa only [Real.norm_eq_abs,sq_abs] using norm_L2_sq g hg

theorem smooth_poisson (hf : ContDiff ℝ ∞ f)
    {u : zeroGraph Ω} (hu : ⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x))
    {g : EuclideanL2 Ω} (hg : ⇑g =ᵐ[Ω.measure] fun x => -lap f x) (w : zeroGraph Ω) :
    inner ℝ (gradZero Ω u) (gradZero Ω w) = inner ℝ g (valueZero Ω w) := by
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun v => inner ℝ (gradZero Ω u) (gradZero Ω v) =
      inner ℝ g (valueZero Ω v)) w ?_ ?_
  · exact isClosed_eq (continuous_const.inner (gradZero Ω).continuous)
      (continuous_const.inner (valueZero Ω).continuous)
  intro φ
  change inner ℝ (gradZero Ω u) (gradTest Ω φ) = inner ℝ g (valTest Ω φ)
  let a (i : Fin 2) (x : Plane) := dd i f x * dd i φ x
  let b (i : Fin 2) (x : Plane) := dd i (dd i f) x * φ x
  have ha (i) : Integrable (a i) Ω.measure :=
    int_cont Ω ((smooth_dd hf i).continuous.mul (smooth_dd φ.contDiff i).continuous)
  have hb (i) : Integrable (b i) Ω.measure :=
    int_cont Ω ((smooth_dd (smooth_dd hf i) i).continuous.mul φ.contDiff.continuous)
  have h (i) : (∫ x, a i x ∂Ω.measure) = -(∫ x, b i x ∂Ω.measure) :=
    ibp_plane (axis i) (smooth_dd hf i) φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [L2.inner_def,L2.inner_def]
  trans ∫ x, a 0 x + a 1 x ∂Ω.measure
  · apply integral_congr_ae
    filter_upwards [hu,Tent.grad_ae φ] with x hx hy
    have hp (p : Plane →L[ℝ] ℝ) (i) : (InnerProductSpace.toDual ℝ Plane).symm p i = p (axis i) := by
      rw [← InnerProductSpace.toDual_symm_apply]
      unfold axis
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hx,hy,PiLp.inner_apply,Fin.sum_univ_two]
    simp only [Real.inner_apply,hp,a,dd]
  rw [integral_add (ha 0) (ha 1),h,h,← neg_add,← integral_add (hb 0) (hb 1),← integral_neg]
  apply integral_congr_ae
  filter_upwards [hg,valTest_ae Ω φ] with x hx hy
  rw [hx,hy,Real.inner_apply]
  unfold b lap
  ring

theorem smooth_poisson_eq (hf : ContDiff ℝ ∞ f)
    {u : zeroGraph Ω} (hu : ⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x))
    {g : EuclideanL2 Ω} (hg : ⇑g =ᵐ[Ω.measure] fun x => -lap f x) :
    SpecGeo.poisson Ω g = u := by
  apply SpecGeo.grad_injective Ω
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,← real_inner_self_eq_norm_sq,
    inner_sub_left,← map_sub,SpecGeo.poisson_spec,smooth_poisson hf hu hg,sub_self]

theorem dense_loads_of_total (S : Submodule ℝ (EuclideanL2 Ω))
    (h : ∀ w : EuclideanL2 Ω, (∀ u ∈ S, inner ℝ w u = 0) → w = 0) :
    Dense (S : Set (EuclideanL2 Ω)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  exact eq_bot_iff.mpr fun w hw => h w ((S.mem_orthogonal' _).mp hw)

end ShapeAnalysis.FEM
