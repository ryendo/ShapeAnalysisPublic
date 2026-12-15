import TriangleSimplicity.EquiSpectrum

/-! The trace-free perturbation as a continuous quadratic form on the reference space. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open Collapse

def reflect (a b : ℝ) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => point (a*u 0 + b*u 1) (b*u 0 - a*u 1)
    map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring }

def shear (a b x y : ℝ) := a*(x^2-y^2)+2*b*x*y
theorem shear_eq (a b : ℝ) (v : Plane) :
    inner ℝ (reflect a b v) v = shear a b (v 0) (v 1) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change inner ℝ (a*v 0+b*v 1) (v 0) + inner ℝ (b*v 0-a*v 1) (v 1) = _
  rw [Real.inner_apply,Real.inner_apply,shear]
  ring

theorem shear_le {a b : ℝ} (hab : a^2+b^2 = 1) (v : Plane) :
    |inner ℝ (reflect a b v) v| ≤ inner ℝ v v := by
  have he : ‖reflect a b v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_plane,norm_plane]
    change (a*v 0+b*v 1)^2+(b*v 0-a*v 1)^2 = _
    linear_combination ((v 0)^2+(v 1)^2)*hab
  rw [real_inner_self_eq_norm_sq,sq,← he]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [he])

def bend (a b : ℝ) (u : V E) :=
  inner ℝ ((reflect a b).compLpL 2 Ω.measure (gradZero Ω u)) (gradZero Ω u)

theorem bend_cont (a b) : Continuous (bend a b) :=
  (((reflect a b).compLpL 2 Ω.measure).continuous.comp (gradZero Ω).continuous).inner
    (gradZero Ω).continuous

theorem bend_le {a b : ℝ} (hab : a^2+b^2 = 1) (u : V E) : |bend a b u| ≤ energy u := by
  rw [bend,energy,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply (abs_integral_le_integral_abs).trans
  refine integral_mono_ae (L2.integrable_inner _ _).abs (L2.integrable_inner _ _) ?_
  filter_upwards [(reflect a b).coeFn_compLpL (gradZero Ω u)] with x hx
  rw [hx]
  exact shear_le hab _

theorem bend_eq (a b) (u : V E) {X Y : Plane → ℝ}
    (hx : (fun v => gradZero Ω u v 0) =ᵐ[Ω.measure] X)
    (hy : (fun v => gradZero Ω u v 1) =ᵐ[Ω.measure] Y) :
    bend a b u = ∫ v, shear a b (X v) (Y v) ∂Ω.measure := by
  rw [bend,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(reflect a b).coeFn_compLpL (gradZero Ω u),hx,hy] with v hv ex ey
  rw [hv,shear_eq,ex,ey]

end TriangleSimplicity.Equi
