import ShapeAnalysis.Analysis.CellEstimate

/-! The cell mean and an explicit L² estimate on a convex planar cell. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM.Cell
variable (Ω : EuclideanDomain 2)

def average (f : Plane → ℝ) := (∫ x, f x ∂Ω.measure) / Ω.measure.real univ

theorem volume_pos : 0 < Ω.measure.real univ := by
  rw [measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [EuclideanDomain.measure,Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact (Ω.carrier.isOpen.measure_pos volume Ω.nonempty_carrier).ne'

theorem centered {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x, f x-average Ω f ∂Ω.measure) = 0 := by
  rw [integral_sub (int_cont Ω hf) (integrable_const _), integral_const,smul_eq_mul,average,
    mul_div_cancel₀ _ (volume_pos Ω).ne',sub_self]

private theorem int_pair {f : Plane × Plane → ℝ} (hf : Continuous f) :
    Integrable f (Ω.measure.prod Ω.measure) := by
  rw [EuclideanDomain.measure,Measure.prod_restrict]
  have h := Ω.isBounded_carrier.isCompact_closure
  exact (hf.continuousOn.integrableOn_compact (h.prod h)).mono_set
    (Set.prod_mono subset_closure subset_closure)

private theorem variance {g : Plane → ℝ} (hg : Continuous g)
    (h0 : (∫ x, g x ∂Ω.measure) = 0) :
    (∫ z : Plane × Plane, (g z.1-g z.2)^2 ∂(Ω.measure.prod Ω.measure)) =
      2 * Ω.measure.real univ * ∫ x, (g x)^2 ∂Ω.measure := by
  have hi : Integrable (fun z : Plane × Plane => (g z.1)^2) (Ω.measure.prod Ω.measure) :=
    int_pair Ω (by fun_prop)
  have hj : Integrable (fun z : Plane × Plane => (g z.2)^2) (Ω.measure.prod Ω.measure) :=
    int_pair Ω (by fun_prop)
  have hk : Integrable (fun z : Plane × Plane => 2*(g z.1*g z.2)) (Ω.measure.prod Ω.measure) :=
    int_pair Ω (by fun_prop)
  have he (z : Plane × Plane) : (g z.1 - g z.2)^2 =
      g z.1^2 + g z.2^2 - 2*(g z.1*g z.2) := by ring
  simp_rw [he]
  rw [integral_sub (f := fun z => g z.1^2 + g z.2^2) (hi.add hj) hk,
    integral_add hi hj,integral_const_mul,integral_prod_mul g g, h0,
    integral_prod _ hi,integral_prod_symm _ hj]
  simp only [integral_const,smul_eq_mul,integral_const_mul]
  ring

theorem mean_error (hc : Convex ℝ (Ω.carrier : Set Plane))
    {h : ℝ} (hd : ∀ x ∈ (Ω.carrier : Set Plane), ∀ y ∈ (Ω.carrier : Set Plane), ‖y-x‖ ≤ h)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, (f x - average Ω f)^2 ∂Ω.measure) ≤
      h^2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂Ω.measure := by
  let g := fun x => f x - average Ω f
  let M := Ω.measure.real univ
  let E := ∫ x, ‖fderiv ℝ f x‖^2 ∂Ω.measure
  let P := Ω.measure.prod Ω.measure
  let a := fun z : Plane × Plane => (f (mid z.1 z.2)-f z.1)^2
  let b := fun z : Plane × Plane => (f (mid z.2 z.1)-f z.2)^2
  have hfc := hf.continuous
  have ha : Integrable a P := int_pair Ω (by unfold a mid segmentPoint; fun_prop)
  have hb : Integrable b P := int_pair Ω (by unfold b mid segmentPoint; fun_prop)
  have hg : Continuous g := hfc.sub continuous_const
  have he : Integrable (fun z : Plane × Plane => (g z.1-g z.2)^2) P := int_pair Ω (by fun_prop)
  have hi : (∫ z, a z ∂P) ≤ M*(h^2/2*E) := by
    rw [integral_prod_symm _ ha]
    have h := integral_mono_ae ha.integral_prod_right (integrable_const (h^2/2*E))
      ((ae_inside Ω).mono fun y hy => mid_estimate hc hd hf y hy)
    rwa [integral_const,smul_eq_mul] at h
  have hj : (∫ z, b z ∂P) ≤ M*(h^2/2*E) := by
    rw [integral_prod _ hb]
    have h := integral_mono_ae hb.integral_prod_left (integrable_const (h^2/2*E))
      ((ae_inside Ω).mono fun y hy => mid_estimate hc hd hf y hy)
    rwa [integral_const,smul_eq_mul] at h
  have hs : (∫ z : Plane × Plane, (g z.1-g z.2)^2 ∂P) ≤ ∫ z, 2*(a z+b z) ∂P := by
    refine integral_mono he ((ha.add hb).const_mul 2) ?_
    intro z
    change (g z.1-g z.2)^2 ≤ 2*(a z+b z)
    have hm : mid z.2 z.1 = mid z.1 z.2 := by unfold mid segmentPoint; module
    unfold g a b
    rw [hm]
    nlinarith only [sq_nonneg (2*f (mid z.1 z.2)-f z.1-f z.2)]
  rw [integral_const_mul,integral_add ha hb] at hs
  have hv := variance Ω hg (centered Ω hfc)
  rw [hv] at hs
  apply le_of_mul_le_mul_left _ (volume_pos Ω)
  change M*(∫ x, (g x)^2 ∂Ω.measure) ≤ M*(h^2*E)
  linarith only [hs,hi,hj]

end ShapeAnalysis.FEM.Cell
