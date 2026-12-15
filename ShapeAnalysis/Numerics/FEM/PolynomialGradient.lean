import ShapeAnalysis.Numerics.FEM.PolynomialLoad
import ShapeAnalysis.Variation.Triangle

/-! Physical gradient moments of integer Dirichlet polynomials. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Reference.Poly

/-- The integer rows represent the two physical derivatives after
multiplication by a common denominator. -/
structure Gradient where
  s : ℤ
  a : Fin 2 → ℤ
  b : Fin 2 → ℤ

def Gradient.valid (G : Gradient) (T : RatTriangle) : Prop :=
  0 < G.s ∧
    (G.a 0 : ℚ) = 3*G.s*T.dx 0 ∧ (G.b 0 : ℚ) = 3*G.s*T.dx 1 ∧
    (G.a 1 : ℚ) = 3*G.s*T.dy 0 ∧ (G.b 1 : ℚ) = 3*G.s*T.dy 1

instance (G : Gradient) (T : RatTriangle) : Decidable (G.valid T) := by
  unfold Gradient.valid
  infer_instance

def Gradient.apply (G : Gradient) (i : Fin 2) (p : Terms) :=
  reduce (shift 0 0 (G.a i) (deriv 0 p) ++ shift 0 0 (G.b i) (deriv 1 p))

open Chart
variable {T : RatTriangle} {G : Gradient}

theorem Gradient.derivative (h : G.valid T) (i : Fin 2) (p : Terms) (x : Plane) :
    eval (G.apply i p) (T.toTriangle.symm x) =
      (G.s : ℝ) * dd i (eval p ∘ T.toTriangle.symm) x := by
  let e := T.toTriangle.symm
  have ha : (G.a i : ℝ) = G.s * col e i 0 := by
    unfold e
    rw [T.inverse_col]
    fin_cases i
    · norm_num; linarith [show (G.a 0 : ℝ) = 3*G.s*(T.dx 0:ℝ) by exact_mod_cast h.2.1]
    · norm_num; linarith [show (G.a 1 : ℝ) = 3*G.s*(T.dy 0:ℝ) by exact_mod_cast h.2.2.2.1]
  have hb : (G.b i : ℝ) = G.s * col e i 1 := by
    unfold e
    rw [T.inverse_col]
    fin_cases i
    · norm_num; linarith [show (G.b 0 : ℝ) = 3*G.s*(T.dx 1:ℝ) by exact_mod_cast h.2.2.1]
    · norm_num; linarith [show (G.b 1 : ℝ) = 3*G.s*(T.dy 1:ℝ) by exact_mod_cast h.2.2.2.2]
  have hc := ((smooth p).differentiable (by simp) (e x)).hasFDerivAt.comp x
    (e.toContinuousAffineMap.hasFDerivAt (x := x))
  change eval (G.apply i p) (e x) = G.s * fderiv ℝ (eval p ∘ e) x (axis i)
  rw [hc.fderiv]
  change _ = (G.s : ℝ) * fderiv ℝ (eval p) (e x) (col e i)
  rw [FEM.split (col e i)]
  simp only [Gradient.apply,eval_reduce,eval_append,Pi.add_apply,eval_shift,pow_zero,mul_one,
    eval_deriv,dd,map_add,map_smul,smul_eq_mul,ha,hb]
  ring

theorem Gradient.component (h : G.valid T) (i : Fin 2) (s : ℤ) (q : Terms)
    {u : zeroGraph T.frame.dom} (hu : ⇑(valueZero T.frame.dom u) =ᵐ[T.frame.dom.measure]
      eval (shift 0 0 s (trial q)) ∘ T.toTriangle.symm) :
    ⇑((G.s : ℝ) • Sobolev.component T.frame.dom (axis i) (gradZero T.frame.dom u)) =ᵐ[T.frame.dom.measure]
      eval (G.apply i (shift 0 0 s (trial q))) ∘ T.toTriangle.symm := by
  let f := eval (shift 0 0 s (trial q)) ∘ T.toTriangle.symm
  let r := (s:ℝ) • (eval q ∘ T.toTriangle.symm)
  have hf : T.polyBubble.p * r = f := by
    ext x
    simp only [RatTriangle.polyBubble,r,f,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      eval_shift,eval_trial,pow_zero,mul_one]
    ring
  obtain ⟨v,hv,hg⟩ := T.polyBubble.realization (q := r)
    (contDiff_const.smul (smooth_comp _ (smooth q)))
  rw [hf] at hv hg
  have he := SpecGeo.Pullback.value_injective _ (Lp.ext (hu.trans hv.symm))
  subst v
  filter_upwards [Lp.coeFn_smul (G.s:ℝ) (Sobolev.component T.frame.dom (axis i)
    (gradZero T.frame.dom u)),component_ae T.frame.dom (axis i) (gradZero T.frame.dom u),hg]
    with x h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,h₃,InnerProductSpace.toDual_symm_apply,
    Function.comp_apply,Gradient.derivative h]
  rfl

end ShapeAnalysis.FEM.Reference.Poly

namespace ShapeAnalysis.SpecGeo

private theorem axis_inner (i : Fin 2) (x : Plane) :
    inner ℝ ((Triangle.velocity (FEM.axis i)).adjoint x) x =
      inner ℝ (inner ℝ x (FEM.axis i)) (inner ℝ x (FEM.axis 1)) := by
  rw [ContinuousLinearMap.adjoint_inner_left,Triangle.velocity_apply,
    real_inner_smul_right,Real.inner_apply]
  simp [FEM.axis,EuclideanSpace.inner_single_right,mul_comm]

set_option maxHeartbeats 400000 in
theorem affineRate_axis {Ω : EuclideanDomain 2} (u : zeroGraph Ω) (i : Fin 2) :
    affineRate u (Triangle.velocity (FEM.axis i)) =
      -(2 * inner ℝ (component Ω (FEM.axis i) (gradZero Ω u))
        (component Ω (FEM.axis 1) (gradZero Ω u))) := by
  refine congrArg (fun t : ℝ => -(2 * t)) ?_
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Pullback.action_ae (Triangle.velocity (FEM.axis i)) (gradZero Ω u),
    component_ae Ω (FEM.axis i) (gradZero Ω u), component_ae Ω (FEM.axis 1) (gradZero Ω u)]
    with x h h₁ h₂
  rw [h,h₁,h₂]
  exact axis_inner i _

end ShapeAnalysis.SpecGeo
