import TriangleSimplicity.FixedMode
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Slices
open Collapse
variable {T : Triangle} {x y : ℝ}

/-- Slice integrals in scaled coordinates. -/
def slice (x y : ℝ) (F : Plane → ℝ) (r : ℝ) := ∫ v in (0:ℝ)..1, F (atPoint x y r v)

theorem integrable_slice (p : Chart T x y) {F : Plane → ℝ} (hc : Continuous F)
    (ho : ∀ q ∉ region T, F q = 0) : Integrable (slice x y F) := by
  have h : Continuous (slice x y F) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r v => F (atPoint x y r v)) (hc.comp (continuous_point x y)) 0 1
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -2/delta y) (b := 2/delta y))
  intro r hr
  by_contra hn
  have hz : ∀ v, F (atPoint x y r v) = 0 := fun v => ho _ fun hi => hn (inside p hi).2.2
  exact hr (by simp [slice,hz])

theorem plane_integrable {F : Plane → ℝ} (hi : Integrable F) :
    Integrable (fun a : ℝ => ∫ b : ℝ, F (point a b)) := by
  let e := fun z : ℝ × ℝ => point z.1 z.2
  have hm : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  have h : Integrable (F ∘ e) (volume.prod volume) :=
    (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  exact h.integral_prod_left

theorem plane_integral {F : Plane → ℝ} (hi : Integrable F) :
    (∫ q, F q) = ∫ a : ℝ, ∫ b : ℝ, F (point a b) := by
  let e := fun z : ℝ × ℝ => point z.1 z.2
  have hm : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  have hg : (∫ z, F z) = ∫ z, (F ∘ e) z := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hg, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi)]
  rfl

theorem exchange (p : Chart T x y) {F : Plane → ℝ} (hi : Integrable F)
    (ho : ∀ q ∉ region T, F q = 0) :
    (∫ r, slice x y F r) = (delta y/2)⁻¹ * (y⁻¹ * ∫ q, F q) := by
  let g := fun a => ∫ b : ℝ, F (point a b)
  have e (r) : slice x y F r = y⁻¹ * g (x+delta y/2*r) := by
    unfold slice
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h (v : ℝ) (hv : v ∉ Ioc (0:ℝ) 1) : F (atPoint x y r v) = 0 := by
      refine ho _ (fun hh => hv ?_)
      have k := inside p hh
      exact ⟨k.1,k.2.1.le.trans (sub_le_self _ (mul_nonneg (delta_pos p.height).le (nonneg p r)))⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h]
    exact (Measure.integral_comp_mul_left (fun b => F (point (x+delta y/2*r) b)) y).trans
      (by rw [abs_of_pos (inv_pos.mpr p.height),smul_eq_mul])
  simp_rw [e]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => g (x+t)),
    abs_of_pos (inv_pos.mpr (half_pos (delta_pos p.height))),smul_eq_mul,
    integral_add_left_eq_self g x,plane_integral hi]
  exact mul_left_comm _ _ _

variable (B : ℝ)

def defect (y : ℝ) (f : Test (domain T)) (q : Plane) :=
  (delta y/2)^2 * (‖fderiv ℝ f q‖^2 - threshold y B * f q^2)

theorem defect_off (y : ℝ) (f : Test (domain T)) (q : Plane) (h : q ∉ region T) :
    defect B y f q = 0 := by
  have hn : q ∉ tsupport f := fun e => h (f.tsupport_subset e)
  have he : fderiv ℝ f q = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e => hn (tsupport_fderiv_subset ℝ e))
  simp [defect,he,image_eq_zero_of_notMem_tsupport hn]

theorem defect_cont (y : ℝ) (f : Test (domain T)) : Continuous (defect B y f) :=
  continuous_const.mul ((SpecGeo.Pullback.grad_continuous f).sub
    (continuous_const.mul (f.contDiff.continuous.pow 2)))

theorem defect_int (y : ℝ) (f : Test (domain T)) : Integrable (defect B y f) := by
  apply (defect_cont B y f).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (region_bounded T).isCompact_closure
    fun q h => subset_closure (by by_contra hq; exact h (defect_off B y f q hq))

private theorem defect_eq (y : ℝ) (f : Test (domain T)) :
    (∫ q, defect B y f q) = (delta y/2)^2 * (First.dir f - threshold y B * First.total f) := by
  have hm : Integrable (fun q => f q^2) volume := by
    apply (f.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (region_bounded T).isCompact_closure
    intro q h
    apply subset_closure
    by_contra hq
    have hn : q ∉ tsupport f := fun e => hq (f.tsupport_subset e)
    exact h (by simp [image_eq_zero_of_notMem_tsupport hn])
  have he := SpecGeo.Pullback.grad_integrable f
  rw [First.total_eq, First.dir_eq, SpecGeo.Pullback.val_sq, SpecGeo.Pullback.grad_sq]
  unfold defect
  rw [integral_const_mul,integral_sub he (hm.const_mul (threshold y B)),integral_const_mul]

theorem unscale (p : Chart T x y) (f : Test (domain T))
    (h : 0 ≤ ∫ r, slice x y (defect B y f) r) :
    threshold y B * First.total f ≤ First.dir f := by
  rw [exchange p (defect_int B y f) (defect_off B y f)] at h
  have hd := half_pos (delta_pos p.height)
  have hg : 0 ≤ ∫ q, defect B y f q :=
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (inv_pos.mpr hd)) (inv_pos.mpr p.height)
  rw [defect_eq B] at hg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hg (sq_pos_of_pos hd))

end TriangleSimplicity.Slices
