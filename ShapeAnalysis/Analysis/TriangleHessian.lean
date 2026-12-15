import ShapeAnalysis.Analysis.TriangleDivergence
import ShapeAnalysis.Analysis.VertexEstimate

/-! The Hessian integral identity and a planar operator norm estimate. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM

variable {f g : Plane → ℝ}

theorem dd_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i x) :
    dd i (f * g) x = dd i f x * g x + f x * dd i g x := by
  unfold dd
  rw [fderiv_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  simp
  ring

theorem dd_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i x) :
    dd i (f - g) x = dd i f x - dd i g x := by
  unfold dd
  rw [fderiv_sub ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  rfl

theorem dd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i) :
    dd i (f + g) = dd i f + dd i g := by
  ext x
  unfold dd
  rw [fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  rfl

theorem dd_smul (hf : ContDiff ℝ ∞ f) (c : ℝ) (i) :
    dd i (c • f) = c • dd i f := by
  ext x
  unfold dd
  rw [fderiv_const_smul ((hf.differentiable (by simp)) x)]
  rfl

def hdet (f : Plane → ℝ) (x : Plane) :=
  dd 0 (dd 0 f) x * dd 1 (dd 1 f) x - dd 0 (dd 1 f) x ^ 2

def lap (f : Plane → ℝ) (x : Plane) := dd 0 (dd 0 f) x + dd 1 (dd 1 f) x

theorem lap_cont (hf : ContDiff ℝ ∞ f) : Continuous (lap f) :=
  (smooth_dd (smooth_dd hf 0) 0).continuous.add (smooth_dd (smooth_dd hf 1) 1).continuous

theorem hdet_cont (hf : ContDiff ℝ ∞ f) : Continuous (hdet f) :=
  ((smooth_dd (smooth_dd hf 0) 0).continuous.mul (smooth_dd (smooth_dd hf 1) 1).continuous).sub
    ((smooth_dd (smooth_dd hf 1) 0).continuous.pow 2)

namespace Reference

def Walls (f : Plane → ℝ) : Prop :=
  (∀ t, f (point (-1) t) = 0) ∧ (∀ t, f (point t (-1)) = 0) ∧
  ∀ t, f (point (1-t) t) = 0

private theorem tangent {p : ℝ → Plane} {v : Plane}
    (hp : ∀ t, HasDerivAt p v t) (hf : ContDiff ℝ ∞ f) (hz : ∀ t, f (p t) = 0) (t) :
    fderiv ℝ f (p t) v = 0 := by
  have e := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hp t)
  rw [show f ∘ p = fun _ => (0:ℝ) from funext hz] at e
  exact e.unique (hasDerivAt_const _ _)

private theorem hyp_deriv (t : ℝ) :
    HasDerivAt (fun s => point (1-s) s) (axis 1 - axis 0) t := by
  have h : point (-1) 1 = axis 1 - axis 0 := by ext i; fin_cases i <;> simp [axis]
  simpa only [mul_one,mul_neg_one,zero_add,← sub_eq_add_neg,h] using line_deriv 1 0 (-1) 1 t

/-- The cofactor of the Hessian applied to the gradient has divergence
twice the Hessian determinant. Its normal component vanishes on every wall. -/
theorem hdet_zero (hf : ContDiff ℝ ∞ f) (hw : Walls f) :
    (∫ x, hdet f x ∂domain.measure) = 0 := by
  let X := dd 0 f
  let Y := dd 1 f
  let a := dd 0 X
  let b := dd 0 Y
  let c := dd 1 Y
  have hx : ContDiff ℝ ∞ X := smooth_dd hf _
  have hy : ContDiff ℝ ∞ Y := smooth_dd hf _
  have ha : ContDiff ℝ ∞ a := smooth_dd hx _
  have hb : ContDiff ℝ ∞ b := smooth_dd hy _
  have hc : ContDiff ℝ ∞ c := smooth_dd hy _
  have hm : dd 1 X = b := dd_comm hf _ _
  let P := X*c - Y*b
  let Q := Y*a - X*b
  have hd : (∫ x, dd 0 P x + dd 1 Q x ∂domain.measure) = 0 := by
    apply divergence_zero ((hx.mul hc).sub (hy.mul hb)) ((hy.mul ha).sub (hx.mul hb))
    · have e : ∀ t, Y (point (-1) t) = 0 := tangent (line_y _) hf hw.1
      have e' : ∀ t, c (point (-1) t) = 0 := tangent (line_y _) hy e
      simp [e,e']
    · have e : ∀ t, X (point t (-1)) = 0 := tangent (line_x _) hf hw.2.1
      have e' : ∀ t, a (point t (-1)) = 0 := tangent (line_x _) hx e
      simp [e,e']
    · have e (t) : (Y-X) (point (1-t) t) = 0 := by
        have h := tangent hyp_deriv hf hw.2.2 t
        rw [map_sub] at h
        exact h
      intro t
      let z := point (1-t) t
      have h₁ : Y z = X z := sub_eq_zero.mp (e t)
      have h₂ := tangent hyp_deriv (hy.sub hx) e t
      rw [map_sub] at h₂
      change dd 1 (Y-X) z - dd 0 (Y-X) z = 0 at h₂
      rw [dd_sub hy hx,dd_sub hy hx,hm] at h₂
      change c z - b z - (b z - a z) = 0 at h₂
      change X z*c z - Y z*b z + (Y z*a z - X z*b z) = 0
      rw [h₁]
      linear_combination X z * h₂
  have hc' : dd 0 c = dd 1 b := dd_comm hy _ _
  have ha' : dd 1 a = dd 0 b := (dd_comm hx 1 0).trans (congrArg (dd 0) hm)
  have hh (x) : dd 0 P x + dd 1 Q x = 2 * hdet f x := by
    unfold P Q
    rw [dd_sub (f := X*c) (g := Y*b) (hx.mul hc) (hy.mul hb),dd_sub (f := Y*a) (g := X*b) (hy.mul ha) (hx.mul hb),
      dd_mul hx hc,dd_mul hy hb,dd_mul hy ha,dd_mul hx hb,hc',ha',hm]
    change a x*c x + X x*dd 1 b x - (b x*b x + Y x*dd 0 b x) +
      (c x*a x + Y x*dd 0 b x - (b x*b x + X x*dd 1 b x)) = 2*(a x*c x - b x^2)
    ring
  simp_rw [hh] at hd
  rw [integral_const_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by norm_num)

end Reference

theorem curvature_le (hf : ContDiff ℝ ∞ f) (x : Plane) :
    Cell.curvature f x ≤ lap f x ^ 2 - 2 * hdet f x := by
  let B := fderiv ℝ (fderiv ℝ f) x
  let R := ‖B.flip (axis 0)‖^2 + ‖B.flip (axis 1)‖^2
  have hr : 0 ≤ R := by unfold R; positivity
  have hh : ‖B‖ ≤ Real.sqrt R := by
    apply B.opNorm_le_bound (by positivity)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [Reference.norm_proj,mul_pow,Real.sq_sqrt hr]
    have h (i) : (B v (axis i))^2 ≤ ‖B.flip (axis i)‖^2 * ‖v‖^2 := by
      have e := pow_le_pow_left₀ (norm_nonneg _) ((B.flip (axis i)).le_opNorm v) 2
      rwa [Real.norm_eq_abs,sq_abs,mul_pow] at e
    unfold R
    rw [add_mul]
    exact add_le_add (h 0) (h 1)
  refine (pow_le_pow_left₀ (norm_nonneg B) hh 2).trans_eq ?_
  rw [Real.sq_sqrt hr]
  unfold R
  rw [Reference.norm_proj,Reference.norm_proj]
  simp only [ContinuousLinearMap.flip_apply,B,← dd_apply hf,dd_comm hf 1 0,lap,hdet]
  ring

theorem curvature_integral {Ω : EuclideanDomain 2} (hf : ContDiff ℝ ∞ f)
    (hd : (∫ x, hdet f x ∂Ω.measure) = 0) :
    (∫ x, Cell.curvature f x ∂Ω.measure) ≤ ∫ x, lap f x ^ 2 ∂Ω.measure := by
  have hi := int_cont Ω ((lap_cont hf).pow 2)
  have hj := (int_cont Ω (hdet_cont hf)).const_mul 2
  refine (integral_mono (int_cont Ω (Cell.curvature_continuous hf))
    (hi.sub hj) (curvature_le hf)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub hi hj,integral_const_mul,hd,mul_zero,sub_zero]
  rfl

end ShapeAnalysis.FEM
