import ShapeAnalysis.Numerics.FEM.ReferenceArea
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Integration of a smooth divergence on the open reference triangle. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM

def dd (i : Fin 2) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x (axis i)

theorem smooth_dd {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i) : ContDiff ℝ ∞ (dd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dd_apply {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i j x) :
    dd i (dd j f) x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
  have h := ((hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) x (𝕜 := ℝ))
  unfold dd
  rw [h.fderiv]
  simp

theorem dd_comm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i j) :
    dd i (dd j f) = dd j (dd i f) := by
  ext x
  rw [dd_apply hf,dd_apply hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) _ _

namespace Reference

private def rect (z : ℝ × ℝ) : Plane := point z.1 z.2

private theorem rect_preserves : MeasurePreserving rect volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private theorem slices {g : Plane → ℝ} (hg : Continuous g) :
    let G := (domain.carrier : Set Plane).indicator g
    (∫ x, g x ∂domain.measure) = (∫ y : ℝ, ∫ x : ℝ, G (point x y)) ∧
    (∫ x, g x ∂domain.measure) = (∫ x : ℝ, ∫ y : ℝ, G (point x y)) := by
  intro G
  have hm := domain.carrier.isOpen.measurableSet
  have hi : Integrable G volume := (integrable_indicator_iff hm).mpr (int_cont domain hg)
  have hr : MeasurableEmbedding rect := by
    apply Measurable.measurableEmbedding rect_preserves.measurable
    intro p q h
    exact Prod.ext (congrArg (fun x : Plane => x 0) h) (congrArg (fun x : Plane => x 1) h)
  have ha : (∫ x, g x ∂domain.measure) = ∫ z : ℝ × ℝ, G (rect z) := by
    rw [rect_preserves.integral_comp hr,show (∫ x, G x) = _ from integral_indicator hm]
    rfl
  have hb := (rect_preserves.integrable_comp hi.aestronglyMeasurable).mpr hi
  exact ⟨ha.trans (integral_prod_symm _ hb),ha.trans (integral_prod _ hb)⟩

private theorem single_slice (p : ℝ → Plane) (v : Plane) (t : ℝ)
    (hp : ∀ s, HasDerivAt p v s)
    (hm : ∀ s, p s ∈ (domain.carrier : Set Plane) ↔ t ∈ Ioo (-1:ℝ) 2 ∧ s ∈ Ioo (-1) (1-t))
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ s, (domain.carrier : Set Plane).indicator (fun x => fderiv ℝ f x v) (p s)) =
      (Ioo (-1:ℝ) 2).indicator (fun z => f (p (1-z)) - f (p (-1))) t := by
  by_cases ht : t ∈ Ioo (-1:ℝ) 2
  · have he : (fun s => (domain.carrier : Set Plane).indicator
        (fun x => fderiv ℝ f x v) (p s)) =
        (Ioo (-1:ℝ) (1-t)).indicator (fun z => fderiv ℝ f (p z) v) := by
      ext s
      by_cases hs : s ∈ Ioo (-1:ℝ) (1-t) <;> simp [indicator,hm,ht,hs]
    rw [he,indicator_of_mem ht,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [ht.2] : (-1:ℝ) ≤ 1-t)]
    have hc : Continuous p := continuous_iff_continuousAt.mpr fun s => (hp s).continuousAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ p)
      (fun s _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hp s))
      ((((hf.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const).intervalIntegrable _ _)
  simp [indicator,hm,ht]

theorem line_deriv (a b u v s : ℝ) :
    HasDerivAt (fun t : ℝ => point (a+t*u) (b+t*v)) (point u v) s := by
  have he : (fun t : ℝ => point (a+t*u) (b+t*v)) =
      (fun t : ℝ => point a b + t • point u v) := by
    ext t i
    fin_cases i <;> simp
  rw [he]
  simpa using (((hasDerivAt_id' s).smul_const (point u v)).const_add (point a b))

theorem line_x (t s : ℝ) :
    HasDerivAt (fun z => point z t) (axis 0) s := by
  have h : point 1 0 = axis 0 := by ext i; fin_cases i <;> simp [axis]
  simpa only [mul_one,zero_add,mul_zero,add_zero,h] using line_deriv 0 t 1 0 s

theorem line_y (t s : ℝ) :
    HasDerivAt (fun z => point t z) (axis 1) s := by
  have h : point 0 1 = axis 1 := by ext i; fin_cases i <;> simp [axis]
  simpa only [mul_one,zero_add,mul_zero,add_zero,h] using line_deriv t 0 0 1 s

theorem divergence_zero {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hl : ∀ t, f (point (-1) t) = 0) (hb : ∀ t, g (point t (-1)) = 0)
    (hh : ∀ t, f (point (1-t) t) + g (point (1-t) t) = 0) :
    (∫ x, dd 0 f x + dd 1 g x ∂domain.measure) = 0 := by
  have hc := (smooth_dd hf 0).continuous
  have hd := (smooth_dd hg 1).continuous
  have hs (x y) : point x y ∈ (domain.carrier : Set Plane) ↔
      -1 < x ∧ -1 < y ∧ x+y < 1 := coords _
  have H (t) := single_slice _ _ t (line_x t) (by
    intro s; rw [hs]; simp only [mem_Ioo]; constructor <;> rintro ⟨a,b,c⟩ <;> grind) hf
  have K (t) := single_slice _ _ t (line_y t) (by
    intro s; rw [hs]; simp only [mem_Ioo]; constructor <;> rintro ⟨a,b,c⟩ <;> grind) hg
  rw [integral_add (int_cont _ hc) (int_cont _ hd),(slices hc).1,(slices hd).2]
  unfold dd
  simp_rw [H,K,hl,hb,sub_zero]
  have heq (G : ℝ → ℝ → ℝ) (x : ℝ) : (Ioo (-1:ℝ) 2).indicator (G x) x =
      (Ioo (-1:ℝ) 2).indicator (fun y => G y y) x := by
    by_cases h : x ∈ Ioo (-1:ℝ) 2 <;> simp [h]
  simp_rw [heq (fun x y => f (point (1-y) x)),heq (fun x y => g (point x (1-y)))]
  rw [integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 2),
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 2)]
  have he := intervalIntegral.integral_comp_sub_left (a := -1) (b := 2)
    (fun x => g (point x (1-x))) 1
  simp only [sub_sub_cancel] at he
  norm_num at he
  rw [← he]
  simp_rw [show ∀ t, f (point (1-t) t) = -g (point (1-t) t) from
    fun t => eq_neg_of_add_eq_zero_left (hh t)]
  rw [intervalIntegral.integral_neg,neg_add_cancel]

end Reference
end ShapeAnalysis.FEM
