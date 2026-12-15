import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ShapeAnalysis.Numerics.FEM.P1Assembly
import ShapeAnalysis.Numerics.FEM.FanFlux
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

def der (f : Plane → ℝ) (a x : Plane) := fderiv ℝ f x a

theorem smooth_der {f : Plane → ℝ} (h : ContDiff ℝ ∞ f) (a : Plane) :
    ContDiff ℝ ∞ (der f a) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem rule {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b x : Plane) :
    der (f * der g b) a x =
    f x * fderiv ℝ (fderiv ℝ g) x a b + der g b x * der f a x := by
  have h := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have e := h.hasFDerivAt.clm_apply (hasFDerivAt_const b x (𝕜 := ℝ))
  unfold der
  rw [(((hf.differentiable (by simp) x).hasFDerivAt).mul e).fderiv]
  simp

/-- Only first derivatives occur after the mixed second derivatives cancel. -/
theorem smooth_balance {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b : Plane) (φ : Test Ω) :
    (∫ x, f x * der g b x * der φ a x ∂Ω.measure) -
    (∫ x, f x * der g a x * der φ b x ∂Ω.measure) =
    (∫ x, der f b x * der g a x * φ x ∂Ω.measure) -
    (∫ x, der f a x * der g b x * φ x ∂Ω.measure) := by
  have h (i j) : (∫ x, f x * der g j x * der φ i x ∂Ω.measure) =
      -(∫ x, der (f * der g j) i x * φ x ∂Ω.measure) :=
    ibp_plane i (hf.mul (smooth_der hg j)) φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have h₁ (i j) : Integrable (fun x => der (f * der g j) i x * φ x) Ω.measure := int_cont Ω ((smooth_der (hf.mul (smooth_der hg j)) i).continuous.mul
    φ.contDiff.continuous)
  have h₂ (i j) : Integrable (fun x => der f i x * der g j x * φ x) Ω.measure := int_cont Ω (((smooth_der hf i).continuous.mul
    (smooth_der hg j).continuous).mul φ.contDiff.continuous)
  rw [h,h,neg_sub_neg,← integral_sub (h₁ b a) (h₁ a b),← integral_sub (h₂ b a) (h₂ a b)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he := (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)) a b
  dsimp only
  rw [rule hf hg,rule hf hg,he]
  ring

end TriangleSimplicity.Edge
