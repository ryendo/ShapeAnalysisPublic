import ShapeAnalysis.Numerics.FEM.Moments
import ShapeAnalysis.Spectrum.Gap

/-! Lower bounds from a vector field on the open domain. Components can be
singular at its boundary, since the argument starts on compactly supported tests. -/
noncomputable section
open Set Filter Topology MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
variable {Ω : EuclideanDomain 2}

/-- A component of a vector field and its directional derivative. -/
structure Flux (Ω : EuclideanDomain 2) (v : Plane) where
  field : Plane → ℝ
  diff : Plane → ℝ
  smooth : ∀ x ∈ (Ω.carrier : Set Plane), ContDiffAt ℝ ∞ field x
  direction : ∀ x ∈ (Ω.carrier : Set Plane), fderiv ℝ field x v = diff x

namespace Flux
variable {v : Plane} (F : Flux Ω v)

def product (φ : Test Ω) : Test Ω where
  toFun x := φ x ^ 2 * F.field x
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ tsupport φ
    · exact (φ.contDiff.contDiffAt.pow 2).mul (F.smooth x (φ.tsupport_subset h))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [hy]
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
    fun x hx => subset_tsupport φ (show φ x ≠ 0 from fun h => hx (by simp [h]))
  tsupport_subset' := (closure_mono (show Function.support (fun x => φ x ^ 2 * F.field x) ⊆
    Function.support φ from fun x hx h => hx (by simp [h]))).trans φ.tsupport_subset

def term (φ : Test Ω) (x : Plane) := fderiv ℝ (F.product φ) x v

theorem integrable (φ : Test Ω) : Integrable (F.term φ) Ω.measure :=
  int_cont Ω (((F.product φ).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem integral (φ : Test Ω) : (∫ x, F.term φ x ∂Ω.measure) = 0 := by
  simpa [term] using ibp_plane (Ω := Ω) (g := fun _ => 1) v contDiff_const
    (F.product φ).contDiff (F.product φ).hasCompactSupport (F.product φ).tsupport_subset

theorem term_eq (φ : Test Ω) (x : Plane) (hx : x ∈ (Ω.carrier : Set Plane)) :
    F.term φ x = φ x ^ 2 * F.diff x + 2 * φ x * F.field x * fderiv ℝ φ x v := by
  have hf := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hg := ((F.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ ((fun y => φ y ^ 2) * F.field) x v = _
  rw [((hf.pow 2).mul hg).fderiv]
  simp [F.direction x hx]
  ring

theorem square (φ : Test Ω) (x : Plane) (hx : x ∈ (Ω.carrier : Set Plane)) :
    (-F.diff x - F.field x ^ 2) * φ x ^ 2 ≤ (fderiv ℝ φ x v)^2 - F.term φ x := by
  rw [F.term_eq φ x hx]
  nlinarith only [sq_nonneg (fderiv ℝ φ x v - φ x * F.field x)]

end Flux

/-- An inequality for all test functions extends to the canonical graph closure. -/
theorem lower_of_flux (F : Flux Ω (axis 0)) (G : Flux Ω (axis 1)) {l : ℝ}
    (hn : ∀ p : Plane →L[ℝ] ℝ, ‖p‖^2 = p (axis 0)^2 + p (axis 1)^2)
    (h : ∀ x ∈ (Ω.carrier : Set Plane),
      l ≤ (-F.diff x - F.field x ^ 2) + (-G.diff x - G.field x ^ 2)) (u : zeroGraph Ω) :
    l * ‖valueZero Ω u‖^2 ≤ ‖gradZero Ω u‖^2 := by
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun w => l * ‖valueZero Ω w‖^2 ≤ ‖gradZero Ω w‖^2) u ?_ ?_
  · exact isClosed_le (continuous_const.mul ((valueZero Ω).continuous.norm.pow 2))
      ((gradZero Ω).continuous.norm.pow 2)
  intro φ
  change l * ‖valTest Ω φ‖^2 ≤ ‖gradTest Ω φ‖^2
  rw [norm_L2_sq _ (valTest_ae Ω φ), norm_L2_sq _ (Tent.grad_ae φ)]
  simp only [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs]
  have hi := int_cont Ω (SpecGeo.Pullback.grad_continuous φ)
  have hj := int_cont Ω (f := fun x => φ x ^ 2) (φ.contDiff.continuous.pow 2)
  have hh : (∫ x, l * φ x ^ 2 ∂Ω.measure) ≤
      ∫ x, ‖fderiv ℝ φ x‖^2 - (F.term φ x + G.term φ x) ∂Ω.measure := by
    refine integral_mono_ae (hj.const_mul _) (hi.sub ((F.integrable φ).add (G.integrable φ))) ?_
    filter_upwards [ae_inside Ω] with x hx
    rw [hn]
    linarith only [mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg (φ x)),
      F.square φ x hx, G.square φ x hx]
  rw [integral_const_mul, integral_sub (g := fun x => F.term φ x + G.term φ x) hi ((F.integrable φ).add (G.integrable φ)),
    integral_add (F.integrable φ) (G.integrable φ), F.integral, G.integral, add_zero, sub_zero] at hh
  exact hh

end ShapeAnalysis.FEM
