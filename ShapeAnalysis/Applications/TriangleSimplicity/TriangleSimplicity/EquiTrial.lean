import TriangleSimplicity.EquiMap

/-! Mass and Dirichlet identities on a dense test subspace. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open SpecGeo.Pullback

def tilt (a b : ℝ) (L : Form) := shear a b (L (axis 0)) (L (axis 1))

theorem int_tilt (a b : ℝ) (φ : Test Ω) :
    Integrable (fun x => tilt a b (fderiv ℝ φ x)) volume := by
  have hc : Continuous (tilt a b) := by unfold tilt shear; fun_prop
  exact (hc.comp (φ.contDiff.continuous_fderiv (by simp))).integrable_of_hasCompactSupport
    ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := tilt a b) (by simp [tilt,shear]))

theorem bend_test (a b : ℝ) (φ : Test Ω) :
    bend a b (trialMap Ω φ) = ∫ x, tilt a b (fderiv ℝ φ x) := by
  have h (i : Fin 2) : (fun x => gradZero Ω (trialMap Ω φ) x i) =ᵐ[Ω.measure]
      fun x => fderiv ℝ φ x (axis i) := by
    filter_upwards [gradTest_ae Ω φ (axis i)] with x hx
    change gradTest Ω φ x i = _
    simpa [axis,EuclideanSpace.inner_single_right] using hx
  rw [bend_eq a b _ (h 0) (h 1)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω.carrier : Set Plane))
    (f := fun x => tilt a b (fderiv ℝ φ x))
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
    (fun ht => hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ ht)))]
  simp [tilt,shear]

theorem energy_test {T : Triangle} {x y : ℝ} (hy : 0 < y) (d : Direction x y)
    (hs : toEqui x y hy ⁻¹' (Ω.carrier : Set Plane) ⊆ (Triangle.domain T).carrier)
    (φ : Test Ω) :
    Collapse.energy (trialMap (Triangle.domain T) (SpecGeo.Pullback.test (toEqui x y hy) hs φ)) =
    jac (toEqui x y hy) * (Doublet.scale x y * (Collapse.energy (trialMap Ω φ) +
      Doublet.strain x y * bend d.a d.b (trialMap Ω φ))) := by
  let e := toEqui x y hy
  change ‖gradTest _ (SpecGeo.Pullback.test e hs φ)‖^2 =
    jac e * (Doublet.scale x y * (‖gradTest Ω φ‖^2 + _))
  rw [grad_sq,grad_sq,bend_test,← integral_const_mul,← integral_add
    (grad_integrable φ) ((int_tilt _ _ φ).const_mul _),← integral_const_mul,← change_variables]
  apply integral_congr_ae
  filter_upwards with v
  have he := ((φ.contDiff.differentiable (by simp)) (e v)).hasFDerivAt.comp v
    (e.toContinuousAffineMap.hasFDerivAt (x := v))
  change ‖fderiv ℝ (φ ∘ e) v‖^2 = _
  rw [he.fderiv]
  exact pulled hy d _

end TriangleSimplicity.Equi
