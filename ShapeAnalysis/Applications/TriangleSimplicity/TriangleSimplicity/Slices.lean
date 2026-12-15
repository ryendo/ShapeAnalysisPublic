import TriangleSimplicity.Riccati
import TriangleSimplicity.Fibre
import TriangleSimplicity.SmoothLower
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Slices
open Collapse
variable {T : Triangle} {x y : ℝ}

def atPoint (x y r v : ℝ) := point (x+delta y/2*r) (y*v)
def u (x y : ℝ) (f : Test (domain T)) (r v : ℝ) := f (atPoint x y r v)
def dx (x y : ℝ) (f : Test (domain T)) (r v : ℝ) :=
  delta y/2 * fderiv ℝ f (atPoint x y r v) (axis 0)
def dy (x y : ℝ) (f : Test (domain T)) (r v : ℝ) :=
  y * fderiv ℝ f (atPoint x y r v) (axis 1)
def z (x : ℝ) := Barrier.weight (2*x-1)

theorem xline (x y v : ℝ) :
    (fun r => atPoint x y r v) = fun r => point x (y*v) + (delta y/2*r) • axis 0 := by
  ext r i
  fin_cases i <;> simp [axis,atPoint]

theorem yline (x y r : ℝ) :
    atPoint x y r = fun v => point (x+delta y/2*r) 0 + (y*v) • axis 1 := by
  ext v i
  fin_cases i <;> simp [axis,atPoint]

theorem continuous_point (x y : ℝ) : Continuous (Function.uncurry (atPoint x y)) := by
  have h : Function.uncurry (atPoint x y) = fun t : ℝ × ℝ =>
      (x+delta y/2*t.1) • axis 0 + (y*t.2) • axis 1 := by
    ext t i
    fin_cases i <;> simp [Function.uncurry,atPoint,axis]
  rw [h]
  fun_prop

theorem continuous_u (x y : ℝ) (f : Test (domain T)) : Continuous (Function.uncurry (u x y f)) :=
  f.contDiff.continuous.comp (continuous_point x y)

theorem continuous_dx (x y : ℝ) (f : Test (domain T)) :
    Continuous (Function.uncurry (dx x y f)) :=
  continuous_const.mul (((f.contDiff.continuous_fderiv (by simp)).comp
    (continuous_point x y)).clm_apply continuous_const)

theorem smooth_u (x y : ℝ) (f : Test (domain T)) (r) : ContDiff ℝ ∞ (u x y f r) := by
  change ContDiff ℝ ∞ (⇑f ∘ atPoint x y r)
  rw [yline]
  exact f.contDiff.comp (contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const))

theorem line_deriv (f : Test (domain T)) (p q : Plane) (c r : ℝ) :
    HasDerivAt (fun t => f (p+(c*t) • q)) (c*fderiv ℝ f (p+(c*r) • q) q) r := by
  have h := ((((hasDerivAt_id' r).const_mul c).smul_const q).const_add p)
  have H := (f.contDiff.differentiable (by simp) (p+(c*r) • q)).hasFDerivAt.comp_hasDerivAt r h
  simpa [Function.comp_def] using H

theorem diff_x (x y : ℝ) (f : Test (domain T)) (r v) :
    HasDerivAt (fun t => u x y f t v) (dx x y f r v) r := by
  unfold dx
  have e := congrFun (xline x y v) r
  have h := line_deriv f (point x (y*v)) (axis 0) (delta y/2) r
  simpa only [← e,show (fun t => f (point x (y*v) + (delta y/2*t) • axis 0)) =
    (fun t => u x y f t v) from funext fun t => congrArg f (congrFun (xline x y v) t).symm] using h

theorem diff_y (x y : ℝ) (f : Test (domain T)) (r) : deriv (u x y f r) = dy x y f r := by
  ext v
  change deriv (⇑f ∘ atPoint x y r) v = y * fderiv ℝ f (atPoint x y r v) (axis 1)
  rw [yline]
  exact (line_deriv f _ _ _ _).deriv

theorem nonneg (p : Chart T x y) (r) : 0 ≤ z x r := by
  unfold z Barrier.weight
  rcases le_total r 0 with h|h
  · exact le_max_of_le_left (div_nonneg (neg_nonneg.mpr h) (by linarith [p.half]))
  · exact le_max_of_le_right (div_nonneg h (by linarith [p.lt_one]))

theorem inside (p : Chart T x y) {r v} (h : atPoint x y r v ∈ region T) :
    0 < v ∧ v < 1-delta y*z x r ∧ r ∈ Icc (-2/delta y) (2/delta y) := by
  let q := atPoint x y r v
  let w := fun i => T.frame.weight i q
  have hw : ∀ i, 0 < w i := T.frame.mem_region.mp h
  have ht : w 0 + w 1 + w 2 = 1 := by simpa only [Fin.sum_univ_three] using T.frame.total q
  have he : w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 = q := by
    have hq := T.frame.reconstruct q
    rw [Fin.sum_univ_three] at hq
    exact hq
  rw [p.right,p.left,p.apex] at he
  have h0 := congrArg (fun t : Plane => t 0) he
  have h1 := congrArg (fun t : Plane => t 1) he
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,q,atPoint,point_zero,point_one,
    mul_zero,zero_add,add_zero,mul_one] at h0 h1
  have hv : w 2 = v := mul_right_cancel₀ p.height.ne' (h1.trans (mul_comm _ _))
  rw [hv] at h0 ht
  have hp : 0 < v := hv ▸ hw 2
  have hx : 0 < x := by linarith [p.half]
  have hu := p.lt_one
  have hd := delta_pos p.height
  have hl : -r < ((1-v)/delta y)*(1+(2*x-1)) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hd]
    linarith only [h0,hw 0]
  have hr : r < ((1-v)/delta y)*(1-(2*x-1)) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hd]
    linarith only [h0,ht,hw 1]
  have hz : z x r < (1-v)/delta y :=
    max_lt ((div_lt_iff₀ (by linarith : 0 < 1+(2*x-1))).mpr hl)
      ((div_lt_iff₀ (by linarith : 0 < 1-(2*x-1))).mpr hr)
  refine ⟨hp, by linarith only [(lt_div_iff₀ hd).mp hz],?_⟩
  rw [div_mul_eq_mul_div,lt_div_iff₀ hd] at hl hr
  rw [mem_Icc,div_le_iff₀ hd,le_div_iff₀ hd]
  constructor
  · linarith only [hl,hu,mul_pos hx hp]
  · linarith only [hr,hx,mul_pos (sub_pos.mpr hu) hp]

theorem off (x y : ℝ) (f : Test (domain T)) {r v}
    (h : atPoint x y r v ∉ region T) :
    u x y f r v = 0 ∧ dx x y f r v = 0 ∧ dy x y f r v = 0 := by
  have hn : atPoint x y r v ∉ tsupport f := fun e => h (f.tsupport_subset e)
  have he : fderiv ℝ f (atPoint x y r v) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e => hn (tsupport_fderiv_subset ℝ e))
  exact ⟨image_eq_zero_of_notMem_tsupport (f := ⇑f) hn,by simp [dx,he],by simp [dy,he]⟩

end TriangleSimplicity.Slices
