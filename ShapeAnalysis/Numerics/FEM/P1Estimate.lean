import ShapeAnalysis.Analysis.VertexEstimate
import ShapeAnalysis.Numerics.FEM.P1Assembly

/-! A geometry-dependent H¹ interpolation estimate for affine triangles. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

/-- Constant gradient of the affine function matching the three vertex values. -/
def nodalGrad (f : Plane → ℝ) : Plane :=
  ∑ i, f (F.vertex i) • F.normal i

/-- Squared error coefficient for a triangle with edge lengths bounded by h. -/
def p1Cost (h : ℝ) := 3 * h^4 * ∑ i, ‖F.normal i‖^2

theorem p1Cost_nonneg (h : ℝ) : 0 ≤ F.p1Cost h := by unfold p1Cost; positivity

theorem leaf_cost (h : ℝ) (d : ℕ) (j : Fin (4^d)) :
    (F.leaf d j).p1Cost (h / 2^d) = F.p1Cost h / 4^d := by
  have H (i) : ‖(F.leaf d j).normal i‖^2 = 4^d * ‖F.normal i‖^2 := by
    have e := F.leaf_stiff d j i i
    rw [stiff,stiff,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,leaf_area] at e
    apply mul_left_cancel₀ F.triangle.area_pos.ne'
    rw [← mul_assoc,mul_comm _ ((4:ℝ)^d),mul_assoc,← e]
    field_simp
  simp only [p1Cost,H,← Finset.mul_sum]
  rw [show (4:ℝ)^d = (2^d:ℝ)^2 by rw [← pow_mul,mul_comm, pow_mul]; norm_num]
  field_simp

theorem nodalGrad_remainder (f : Plane → ℝ) (x : Plane) :
    F.nodalGrad f - (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x) =
      ∑ i, Cell.remainder f (F.vertex i) x • F.normal i := by
  apply ext_inner_right ℝ
  intro y
  have E (i) : inner ℝ (F.normal i) y = F.weight i y - F.weight i 0 := by
    rw [normal,InnerProductSpace.toDual_symm_apply]
    simpa using! (F.weight i).linearMap_vsub y (0 : Plane)
  have A : ∑ i, inner ℝ (F.normal i) y = 0 := by
    simp only [E,Finset.sum_sub_distrib,F.total,sub_self]
  have B : ∑ i, inner ℝ (F.normal i) y • F.vertex i = y := by
    simp only [E,sub_smul,Finset.sum_sub_distrib,F.reconstruct,sub_zero]
  have C := congrArg (fderiv ℝ f x) B
  simp only [map_sum,map_smul,smul_eq_mul] at C
  simp only [inner_sub_left,nodalGrad,sum_inner,real_inner_smul_left,
    InnerProductSpace.toDual_symm_apply,Cell.remainder,map_sub,sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,A,mul_zero,sub_zero]
  rw [← C]
  simp only [mul_comm]

private theorem point_error (f : Plane → ℝ) (x : Plane) :
    ‖F.nodalGrad f - (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x)‖^2 ≤
      (∑ i, Cell.remainder f (F.vertex i) x ^ 2) * ∑ i, ‖F.normal i‖^2 := by
  rw [nodalGrad_remainder]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul]
  simpa only [Real.norm_eq_abs,sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖Cell.remainder f (F.vertex i) x‖) (fun i => ‖F.normal i‖)

theorem nodal_error {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    {h : ℝ} (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ h) :
    (∫ x, ‖F.nodalGrad f - (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x)‖^2
        ∂F.dom.measure) ≤ F.p1Cost h * ∫ x, Cell.curvature f x ∂F.dom.measure := by
  have hv (i) : F.vertex i ∈ F.hull := subset_convexHull ℝ _ (mem_range_self i)
  have diam : Metric.diam F.hull ≤ h := by
    rw [hull,convexHull_diam]
    apply Metric.diam_le_of_forall_dist_le ((norm_nonneg _).trans (hd 0 0))
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [dist_eq_norm]
    exact hd i j
  have hb : Bornology.IsBounded F.hull :=
    ((Set.finite_range F.vertex).isCompact_convexHull ℝ).isBounded
  have he (i) : (∫ x, Cell.remainder f (F.vertex i) x ^ 2 ∂F.dom.measure) ≤
      h^4 * ∫ x, Cell.curvature f x ∂F.dom.measure := by
    apply Cell.vertex_estimate hf
    · intro t ht x hx
      exact (convex_convexHull ℝ _).combo_self_interior_mem_interior (hv i) hx
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    · intro x hx
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hb (interior_subset hx) (hv i)).trans diam
  have hi (i) (_ : i ∈ Finset.univ) := int_cont F.dom
    ((Cell.remainder_continuous hf (F.vertex i)).pow 2)
  have hc := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hf.continuous_fderiv (by simp))
  refine (integral_mono (int_cont F.dom ((continuous_const.sub hc).norm.pow 2))
    ((integrable_finsetSum _ hi).mul_const _) (F.point_error f)).trans ?_
  rw [integral_mul_const,integral_finsetSum _ hi]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => he i)
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,p1Cost]
  ring

end ShapeAnalysis.FEM.Frame
