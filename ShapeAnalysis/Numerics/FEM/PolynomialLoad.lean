import ShapeAnalysis.Numerics.FEM.PolynomialMoments
import ShapeAnalysis.Certificates.AffineTriangle
import ShapeAnalysis.Analysis.TriangleTransport

/-! Transport a polynomial bubble and its exact negative Laplacian to a rational triangle. -/
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
namespace Reference.Poly

/-- Integer coefficients for a positive multiple of the physical negative Laplacian.
The mixed coefficient includes the factor two. -/
structure Operator where
  s : ℤ
  xx : ℤ
  xy : ℤ
  yy : ℤ

def Operator.load (A : Operator) (p : Terms) : Terms :=
  reduce (shift 0 0 A.xx (deriv 0 (deriv 0 p)) ++
    shift 0 0 A.xy (deriv 0 (deriv 1 p)) ++ shift 0 0 A.yy (deriv 1 (deriv 1 p)))

def Operator.valid (A : Operator) (T : RatTriangle) : Prop :=
  0 < A.s ∧ (A.xx : ℚ) = -9*A.s*T.energy 0 0 ∧
    (A.xy : ℚ) = -18*A.s*T.energy 0 1 ∧ (A.yy : ℚ) = -9*A.s*T.energy 1 1

instance (A : Operator) (T : RatTriangle) : Decidable (A.valid T) := by
  unfold Operator.valid
  infer_instance

end Reference.Poly
namespace RatTriangle
open Reference Reference.Poly Reference.Chart
variable (T : RatTriangle)

theorem preimage_domain :
    T.toTriangle.symm ⁻¹' (domain.carrier : Set Plane) = (T.frame.dom.carrier : Set Plane) := by
  change T.toTriangle.symm ⁻¹' Reference.frame.triangle.region = T.frame.triangle.region
  rw [← T.image,Triangle.region_transform]
  ext x
  exact ⟨fun h => ⟨T.toTriangle.symm x,h,T.toTriangle.apply_symm_apply x⟩,by
    rintro ⟨y,hy,rfl⟩
    simpa only [mem_preimage,ContinuousAffineEquiv.symm_apply_apply] using hy⟩

theorem inverse_coords (x : Plane) : T.toTriangle.symm x = T.coords x := by
  apply T.toTriangle.injective
  rw [ContinuousAffineEquiv.apply_symm_apply]
  change x = T.chart (T.coords x)
  have h := T.reconstruct x
  have e := T.total x
  rw [Fin.sum_univ_three] at h e
  rw [show T.weight 2 x = 1 - T.weight 0 x - T.weight 1 x by linarith] at h
  exact h.symm.trans (by ext k; simp [chart,coords]; ring)

theorem inverse_col (i j : Fin 2) :
    col T.toTriangle.symm i j =
      3 * (if i = 0 then (T.dx j.castSucc : ℝ) else (T.dy j.castSucc : ℝ)) := by
  have he : col T.toTriangle.symm i =
      T.toTriangle.symm (axis i) - T.toTriangle.symm 0 := by
    have h := congrFun (AffineMap.decomp T.toTriangle.symm.toAffineEquiv.toAffineMap) (axis i)
    change T.toTriangle.symm (axis i) = col T.toTriangle.symm i + T.toTriangle.symm 0 at h
    rw [h,add_sub_cancel_right]
  rw [he,T.inverse_coords,T.inverse_coords]
  fin_cases i <;> fin_cases j <;> simp [coords,weight,axis] <;> ring

variable {A : Operator}

theorem load_eq (ha : A.valid T) (p : Terms) (x : Plane) :
    eval (A.load p) (T.toTriangle.symm x) =
      (A.s:ℝ) * -lap (eval p ∘ T.toTriangle.symm) x := by
  have hx : (A.xx:ℝ) = -9*A.s*(T.energy 0 0 : ℝ) := by exact_mod_cast ha.2.1
  have hy : (A.yy:ℝ) = -9*A.s*(T.energy 1 1 : ℝ) := by exact_mod_cast ha.2.2.2
  have hz : (A.xy:ℝ) = -18*A.s*(T.energy 0 1 : ℝ) := by exact_mod_cast ha.2.2.1
  rw [lap_comp _ (smooth p)]
  simp only [Operator.load,eval_reduce,eval_append,Pi.add_apply,eval_shift,pow_zero,
    mul_one,eval_deriv,hx,hy,hz,Form.apply,lap,coefficients,inverse_col,energy]
  norm_num
  ring

noncomputable def polyBubble : Bubble T.frame.dom where
  p := Quartic.bubble.p ∘ T.toTriangle.symm
  smooth := smooth_comp _ Quartic.bubble.smooth
  pos x hx := Quartic.bubble.pos _ (show x ∈ T.toTriangle.symm ⁻¹' (domain.carrier : Set Plane)
    by rwa [T.preimage_domain])
  boundary x hx := by
    apply Quartic.bubble.boundary
    change x ∈ T.toTriangle.symm.toHomeomorph ⁻¹' frontier (domain.carrier : Set Plane)
    rw [Homeomorph.preimage_frontier]
    change x ∈ frontier (T.toTriangle.symm ⁻¹' (domain.carrier : Set Plane))
    rwa [T.preimage_domain]

/-- The two integer polynomials represent a Dirichlet trial and its
full weak load, with the same positive scaling on both sides. -/
theorem poly_solution (ha : A.valid T) (q : Terms) :
    ∃ (u : zeroGraph T.frame.dom) (g : EuclideanL2 T.frame.dom),
      (∀ w, inner ℝ (gradZero T.frame.dom u) (gradZero T.frame.dom w) =
        inner ℝ g (valueZero T.frame.dom w)) ∧
      (⇑(valueZero T.frame.dom u) =ᵐ[T.frame.dom.measure]
        eval (shift 0 0 A.s (trial q)) ∘ T.toTriangle.symm) ∧
      (⇑g =ᵐ[T.frame.dom.measure] eval (A.load (trial q)) ∘ T.toTriangle.symm) := by
  let f := eval (trial q) ∘ T.toTriangle.symm
  have hf := smooth_comp T.toTriangle.symm (smooth (trial q))
  obtain ⟨u,hu,hv⟩ := T.polyBubble.realization (smooth_comp T.toTriangle.symm (smooth q))
  have he : T.polyBubble.p * (eval q ∘ T.toTriangle.symm) = f := by
    unfold f
    rw [eval_trial]
    rfl
  rw [he] at hu hv
  obtain ⟨g,hg⟩ := continuous_load T.frame.dom (lap_cont hf).neg
  refine ⟨(A.s:ℝ) • u,(A.s:ℝ) • g,?_,?_,?_⟩
  · intro w
    rw [map_smul,real_inner_smul_left,real_inner_smul_left,smooth_poisson hf hv hg]
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul (A.s:ℝ) (valueZero T.frame.dom u),hu] with x hs hx
    simp only [hs,Pi.smul_apply,hx,smul_eq_mul,f,Function.comp_apply,eval_shift,pow_zero,mul_one]
  · filter_upwards [Lp.coeFn_smul (A.s:ℝ) g,hg] with x hs hx
    simp only [hs,Pi.smul_apply,hx,smul_eq_mul,Pi.neg_apply,Function.comp_apply,T.load_eq ha]

end RatTriangle
end ShapeAnalysis.FEM
