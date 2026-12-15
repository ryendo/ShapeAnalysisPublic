import TriangleSimplicity.BandFloor
import TriangleSimplicity.Third
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Fibre
variable {s : Spec} {d z : ℝ} {x m v : ℤ}

private theorem mix {t N F D A B C u : ℝ}
    (h₁ : A*N ≤ D) (h₂ : C*(N-F) ≤ D)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : F ≤ N) (hf : 0 ≤ F)
    (hu : B+u ≤ (1-t)*A) (hc : -min u 0 ≤ t*C) :
    u*F ≤ D - B*N := by
  have h := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht')
  have k := mul_le_mul_of_nonneg_left h₂ ht
  have l := mul_le_mul_of_nonneg_right hu (hf.trans hn)
  have r := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hn)
  have p := mul_le_mul_of_nonneg_right (min_le_left u 0) (sub_nonneg.mpr hn)
  linarith only [h,k,l,r,p]

theorem fibre (h : Active s d) (e : floorOK s x m v) (hx : 0 ≤ x)
    (hu : (x:ℝ)/m ≤ z) (hz : 0 ≤ z)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : f 0 = 0)
    (hout : ∀ w, 1-d*z ≤ w → f w = 0) :
    V v * component f^2 ≤ (sqInt (deriv f)-π^2*sqInt f)/d - s.L*sqInt f := by
  have hd := h.pos
  have hm := component_bound hf.continuous
  have hv := (of_decide_eq_true e).2.1
  have hn := (sq_nonneg _).trans hm
  by_cases hh : d*z < 1
  · have hs := sharp hf ha (hout 1 (sub_le_self _ (mul_nonneg hd.le hz)))
    have he : 3*π^2/d*(sqInt f-component f^2) ≤ (sqInt (deriv f)-π^2*sqInt f)/d := by
      rw [component,mul_pow,Real.sq_sqrt (by norm_num),div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hd]
      exact hs
    have hb : base d z * sqInt f ≤ (sqInt (deriv f)-π^2*sqInt f)/d := by
      have ht := cap hf ha (sub_pos.mpr hh) (sub_le_self _ (mul_nonneg hd.le hz)) hout
      have hp : (9.86:ℝ) ≤ π^2 := by
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2]
      have hπ := mul_le_mul_of_nonneg_right hp
        (show 0 ≤ z*(2-d*z)*sqInt f by exact mul_nonneg (mul_nonneg hz (by linarith)) hn)
      have ho := sub_pos.mpr hh
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos ho)] at ht
      unfold base
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (sq_pos_of_pos ho) hd]
      linarith only [ht,mul_le_mul_of_nonneg_right hπ hd.le]
    obtain ⟨hp,hp',hk⟩ := h.tail hv
    exact mix hb he hp hp' hm (sq_nonneg _)
      (active_floor h e hx hu hh) hk
  have he : sqInt f = 0 := by
    unfold sqInt Fibre.integral
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [hout x (by linarith [hx.1])]; norm_num
  rw [he] at hm ⊢
  have h0 : 0 ≤ sqInt (deriv f) := intervalIntegral.integral_nonneg zero_le_one
    (f := fun w => deriv f w^2) (fun _ _ => sq_nonneg _)
  rw [le_antisymm hm (sq_nonneg _)]
  simpa using div_nonneg h0 hd.le

open Slices Collapse SpectralGeometry.Sobolev

theorem slice_floor {T : Triangle} {X y r : ℝ} (p : Chart T X y)
    (h : Active s (delta y)) (e : floorOK s x m v) (hx : 0 ≤ x)
    (hu : (x:ℝ)/m ≤ Slices.z X r) (f : Test (domain T)) :
    deriv (project X y f) r ^ 2 + V v * project X y f r ^ 2 ≤
      slice X y (defect s.L y f) r := by
  rw [slice_eq _ p,(proj_deriv X y f r).deriv]
  have ha : u X y f r 0 = 0 :=
    (off X y f (r := r) (v := 0) (fun h => (lt_irrefl _) (inside p h).1)).1
  have hout (w) (hw : 1-delta y*Slices.z X r ≤ w) : u X y f r w = 0 :=
    (off X y f (r := r) (v := w) fun h => (inside p h).2.1.not_ge hw).1
  rw [add_sub_assoc]
  exact add_le_add (component_bound (section_cont (continuous_dx X y f) r))
    (fibre h e hx hu (nonneg p r) (smooth_u X y f r) ha hout)

end TriangleSimplicity.Band
