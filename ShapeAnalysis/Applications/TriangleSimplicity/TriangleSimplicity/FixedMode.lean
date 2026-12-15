import TriangleSimplicity.Slices
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Slices
open Collapse
variable {T : Triangle} {x y : ℝ}

/-! The fixed transverse coefficient and its horizontal derivative. -/

def project (x y : ℝ) (f : Test (domain T)) (r : ℝ) := Fibre.component (u x y f r)

theorem section_cont {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F)) (r : ℝ) :
    Continuous (F r) := h.comp (continuous_const.prodMk continuous_id)

theorem component_cont {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F)) :
    Continuous fun r => Fibre.component (F r) := by
  have hc : Continuous (Function.uncurry (fun r v => F r v*Fibre.mode v)) :=
    h.mul (Fibre.mode_cont.continuous.comp continuous_snd)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1)

theorem component_deriv {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hd : ∀ r v, HasDerivAt (fun t => F t v) (G r v) r) (r : ℝ) :
    HasDerivAt (fun t => Fibre.component (F t)) (Fibre.component (G r)) r := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let A := fun t v => F t v*Fibre.mode v
  let B := fun t v => G t v*Fibre.mode v
  have ha (t) : Continuous (A t) := (section_cont hF t).mul Fibre.mode_cont.continuous
  have hb : Continuous (Function.uncurry B) := hG.mul (Fibre.mode_cont.continuous.comp continuous_snd)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := r-1) (b := r+1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hb.continuousOn
  have hs : Icc (r-1) (r+1) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hbound : ∀ᵐ v ∂μ, ∀ t ∈ Icc (r-1) (r+1), ‖B t v‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv t ht
    exact hC (t,v) ⟨ht,Ioc_subset_Icc_self hv⟩
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := B) (μ := μ) (bound := fun _ => C) hs
    (Eventually.of_forall fun t => (ha t).aestronglyMeasurable) (ha r).integrableOn_Ioc
    (section_cont hb r).aestronglyMeasurable hbound (integrable_const C)
    (Eventually.of_forall fun v t _ => (hd t v).mul_const _)
  unfold Fibre.component Fibre.coeff
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  exact h.2.const_mul _

theorem proj_deriv (x y : ℝ) (f : Test (domain T)) (r) :
    HasDerivAt (project x y f) (Fibre.component (dx x y f r)) r :=
  component_deriv (continuous_u x y f) (continuous_dx x y f) (diff_x x y f) r

theorem proj_ac (x y : ℝ) (f : Test (domain T)) : Barrier.LocalAC (project x y f) := by
  have hl : ContDiff ℝ 1 (project x y f) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (proj_deriv x y f r).differentiableAt,?_⟩
    rw [show deriv (project x y f) = fun r => Fibre.component (dx x y f r) from
      funext fun r => (proj_deriv x y f r).deriv]
    exact component_cont (continuous_dx x y f)
  exact fun a b => hl.contDiffOn.absolutelyContinuousOnInterval

def evaluate (T : Triangle) (x y r : ℝ) : Test (domain T) →ₗ[ℝ] ℝ where
  toFun f := project x y f r
  map_add' f g := by
    have hi (w : Test (domain T)) : IntervalIntegrable
        (fun v => u x y w r v * Fibre.mode v) volume 0 1 :=
      ((smooth_u x y w r).continuous.mul Fibre.mode_cont.continuous).intervalIntegrable _ _
    have h (v) : u x y (f+g) r v = u x y f r v + u x y g r v := rfl
    simp only [project,Fibre.component,Fibre.coeff,h,add_mul]
    rw [intervalIntegral.integral_add (hi f) (hi g),mul_add]
  map_smul' k f := by
    have h (v) : u x y (k • f) r v = k * u x y f r v := rfl
    simp only [project,Fibre.component,Fibre.coeff,h,mul_assoc,intervalIntegral.integral_const_mul,
      RingHom.id_apply,smul_eq_mul]
    ring

end TriangleSimplicity.Slices
