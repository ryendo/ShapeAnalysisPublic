import ShapeAnalysis.Analysis.TriangleEllipticity

/-! Affine covariance of the Hessian determinant and the elliptic load. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference

namespace Chart
variable (e : Plane ≃ᴬ[ℝ] Plane)

def col (i : Fin 2) := e.toAffineEquiv.linear (axis i)

def cross := (col e 0) 0 * (col e 1) 1 - (col e 0) 1 * (col e 1) 0

theorem cross_ne : cross e ≠ 0 := by
  intro he
  let u := col e 0
  let v := col e 1
  have hl (a b : ℝ) (h : a • u - b • v = 0) : b = 0 := by
    have hz : a • axis 0 - b • axis 1 = 0 := by
      apply e.toAffineEquiv.linear.injective
      rw [map_sub,map_smul,map_smul,map_zero]
      exact h
    have hh := congrArg (fun x : Plane => x 1) hz
    simpa [axis] using hh
  have hu : u = 0 := by
    ext i
    change u i = 0
    apply hl (v i)
    ext j
    change u 0 * v 1 - u 1 * v 0 = 0 at he
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hz : axis 0 = 0 := e.toAffineEquiv.linear.injective (hu.trans (map_zero _).symm)
  simpa [axis] using congrArg (fun x : Plane => x 0) hz

def coefficients : Form where
  t := ((col e 0 0)^2 + (col e 1 0)^2 + (col e 0 1)^2 + (col e 1 1)^2)/2
  u := ((col e 0 0)^2 + (col e 1 0)^2 - (col e 0 1)^2 - (col e 1 1)^2)/2
  v := col e 0 0 * col e 0 1 + col e 1 0 * col e 1 1

theorem definite : (coefficients e).Definite := by
  have h : (coefficients e).t^2 - ((coefficients e).u^2 + (coefficients e).v^2) = cross e ^ 2 := by
    simp only [coefficients,cross]
    ring
  exact sub_pos.mp (h.trans_gt (sq_pos_of_ne_zero (cross_ne e)))

variable {f : Plane → ℝ}

theorem smooth_comp (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (f ∘ e) :=
  hf.comp e.toContinuousAffineMap.contDiff

private theorem dd_comp (hf : ContDiff ℝ ∞ f) (i) :
    dd i (f ∘ e) = (fun y => fderiv ℝ f y (col e i)) ∘ e := by
  ext x
  have h := (hf.differentiable (by simp) (e x)).hasFDerivAt.comp x
    (e.toContinuousAffineMap.hasFDerivAt (x := x))
  unfold dd
  rw [h.fderiv]
  rfl

private theorem decompose (v : Plane) : v = v 0 • axis 0 + v 1 • axis 1 := by
  ext i
  fin_cases i <;> simp [axis]

theorem hessian_comp (hf : ContDiff ℝ ∞ f) (i j x) :
    dd i (dd j (f ∘ e)) x =
      col e i 0 * col e j 0 * dd 0 (dd 0 f) (e x) +
      (col e i 0 * col e j 1 + col e i 1 * col e j 0) * dd 0 (dd 1 f) (e x) +
      col e i 1 * col e j 1 * dd 1 (dd 1 f) (e x) := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  have ha := (h.differentiable (by simp) (e x)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (col e j) (e x) (𝕜 := ℝ))
  rw [dd_comp e hf,dd_comp e (h.clm_apply contDiff_const),Function.comp_apply,ha.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply]
  conv_lhs => rw [decompose (col e i),decompose (col e j)]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,← dd_apply hf,dd_comm hf 1 0]
  ring

theorem lap_comp (hf : ContDiff ℝ ∞ f) (x) :
    -lap (f ∘ e) x = (coefficients e).apply f (e x) := by
  simp only [Form.apply,coefficients,lap,hessian_comp e hf]
  ring

theorem hdet_comp (hf : ContDiff ℝ ∞ f) (x) :
    hdet (f ∘ e) x = cross e ^ 2 * hdet f (e x) := by
  simp only [hdet,cross,hessian_comp e hf]
  ring

end Chart
end ShapeAnalysis.FEM.Reference
