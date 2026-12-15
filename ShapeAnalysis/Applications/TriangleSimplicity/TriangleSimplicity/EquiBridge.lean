import TriangleSimplicity.EquiSignal

/-! Bridge from weak values and gradients to the four finite sums. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral
open Collapse

theorem val_pair (r t) : ⇑(valueZero Ω (Equi.pair r t)) =ᵐ[Ω.measure] bundle s0 (d0 r t) := by
  have h (i) : ⇑(valueZero Ω (state i 2 1)) =ᵐ[Ω.measure] mode i 2 1 := by
    rw [value_eq]
    exact ClosedDomain.agrees _ _ _ (fun _ => rfl)
  rw [Equi.pair,map_add,map_smul,map_smul,← signal]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [Lp.coeFn_smul r (valueZero Ω (state false 2 1)),
    Lp.coeFn_smul t (valueZero Ω (state true 2 1)),h false,h true] with x hr ht hf hg
  simp only [Pi.add_apply,hr,ht,Pi.smul_apply,smul_eq_mul,hf,hg]

theorem grad_pair (r t) (i : Fin 2) :
    (fun x => gradZero Ω (Equi.pair r t) x i) =ᵐ[Ω.measure]
    fun x => fderiv ℝ (bundle s0 (d0 r t)) x (axis i) := by
  have dual (p : Form) : ((InnerProductSpace.toDual ℝ Plane).symm p) i = p (axis i) := by
    rw [← InnerProductSpace.toDual_symm_apply]
    unfold axis
    rw [EuclideanSpace.inner_single_right]; simp
  rw [Equi.pair,map_add,map_smul,map_smul,← signal]
  let g (b) := gradZero Ω (state b 2 1)
  filter_upwards [Lp.coeFn_add (r • g false) (t • g true),Lp.coeFn_smul r (g false),
    Lp.coeFn_smul t (g true),grad_eq false 2 1,grad_eq true 2 1] with x he hr ht hf hg
  have f := ((smooth_mode false 2 1).differentiable (by simp) x).hasFDerivAt.const_mul r
  have h := ((smooth_mode true 2 1).differentiable (by simp) x).hasFDerivAt.const_mul t
  unfold g at he hr ht
  rw [(f.fun_add h).fderiv,he,Pi.add_apply,hr,ht,Pi.smul_apply,Pi.smul_apply,hf,hg,
    PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,dual,dual,add_apply,smul_apply,smul_apply]

def sq (w d) := ∫ x, bundle w d x ^ 2 ∂Ω.measure

theorem mass_eq (r t) : mass (Equi.pair r t) = sq s0 (d0 r t) := by
  rw [mass,← real_inner_self_eq_norm_sq,L2.inner_def,sq]
  apply integral_congr_ae
  filter_upwards [val_pair r t] with x hx
  rw [hx,Real.inner_apply,pow_two]

def mix (a b x y z : ℝ) := a*(x-y/3) + (2*h*b/3)*(z-x-y)

theorem shear_mix (a b x y : ℝ) : shear a b x (y/(2*h)) = mix a b (x^2) (y^2) ((x+y)^2) := by
  have he : y/(2*h) = (2*h/3)*y := by
    rw [div_eq_iff (by have := hpos; positivity)]
    linear_combination -4/3*y*hsq
  rw [he,shear,mix]
  linear_combination -4/9*a*y^2*hsq

theorem bend_eq_mix (a b r t) : bend a b (Equi.pair r t) =
    mix a b (sq sx (d1 r t)) (sq sy (d1 r t)) (sq sz (d1 r t)) := by
  let d := d1 r t
  have hx : (fun v => gradZero Ω (Equi.pair r t) v 0) =ᵐ[Ω.measure] bundle sx d :=
    (grad_pair r t 0).trans (Eventually.of_forall (along_x r t))
  have hy : (fun v => gradZero Ω (Equi.pair r t) v 1) =ᵐ[Ω.measure]
      (fun v => bundle sy d v/(2*h)) := by
    refine (grad_pair r t 1).trans (Eventually.of_forall fun v => ?_)
    rw [eq_div_iff (by have := hpos; positivity),mul_comm]
    exact along_y r t v
  have hi (w) : Integrable (fun x => bundle w d x ^ 2) Ω.measure :=
    int_cont Ω ((cont_bundle w d).pow 2)
  rw [bend_eq a b _ hx hy]
  have he (v) : shear a b (bundle sx d v) (bundle sy d v/(2*h)) =
      mix a b (bundle sx d v ^ 2) (bundle sy d v ^ 2) (bundle sz d v ^ 2) := by
    rw [shear_mix,along_z]
  simp_rw [he]
  unfold mix
  have io : Integrable (fun x => bundle sx d x ^ 2 - bundle sy d x ^ 2 / 3) Ω.measure :=
    (hi sx).sub ((hi sy).div_const 3)
  have iz : Integrable (fun x => bundle sz d x ^ 2 - bundle sx d x ^ 2) Ω.measure :=
    (hi sz).sub (hi sx)
  have iz' : Integrable (fun x => bundle sz d x ^ 2 - bundle sx d x ^ 2 - bundle sy d x ^ 2) Ω.measure :=
    iz.sub (hi sy)
  rw [integral_add (io.const_mul a) (iz'.const_mul (2*h*b/3)),integral_const_mul,
    integral_const_mul,integral_sub (hi sx) ((hi sy).div_const 3),integral_div,
    integral_sub iz (hi sy),integral_sub (hi sz) (hi sx)]
  rfl

end Integral
end TriangleSimplicity.Equi
