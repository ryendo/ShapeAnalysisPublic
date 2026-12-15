import TriangleSimplicity.EquiGap
import TriangleSimplicity.RightBox

/-! Two analytic disks that can eliminate whole grid cells. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle
namespace TriangleSimplicity.Disks
open Doublet

theorem first_control : Control (-17) 7.5 := by
  intro b r z c h
  have h₁ := (abs_le.mp (h (1/10))).2
  have h₂ := (abs_le.mp (h (-23/130))).1
  unfold splitRate at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right levels.2.2.2.1 (sq_nonneg b),sq_nonneg b]

theorem second_control : Control 16.8 2.57 := by
  intro b r z c h
  have h₁ := (abs_le.mp (h (8/25))).2
  have h₂ := (abs_le.mp (h (-2144/3925))).1
  unfold splitRate at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right levels.2.2.2.1 (sq_nonneg b),sq_nonneg b]

theorem gap {T m η} (hm : 0 < m) (hp : 0 < η) (hs : η ≤ 0.166)
    (F : Doublet.Frame T m η) :
    eigenvalue T 2 + 0.2*m*η ≤ eigenvalue T 3 := by
  have h := F.gap_of_control hm hp first_control second_control (by
    linarith only [mul_le_mul_of_nonneg_left levels.2.1 (show 0 ≤ 1+7.5*η by positivity),
      levels.2.2.1,hs]) (by linarith) (by linarith only [levels.2.2.2.1,hs])
  linarith only [h]

def disk (d l x y : ℝ) : Prop := y^2+(x-1/2)^2+d ≤ l*y

theorem equi {T x y} (p : Chart T x y) (h : disk (3/4) 1.7564 x y) : SimpleSecond T := by
  have hd : 0 < denom x y := by unfold denom; positivity
  have ha : denom x y ≤ 1.7564*y := h
  have hy := p.height
  have hp := strain_pos p
  have hs : strain x y ≤ 0.166 := by
    rw [strain,div_le_iff₀ hd]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have he : (dev x y)^2 + 3*(x-1/2)^2 = (denom x y)^2 - 3*y^2 := by
      unfold dev denom; ring
    rw [he]
    linarith only [pow_le_pow_left₀ hd.le ha 2,sq_nonneg y]
  have hm : 0 < Doublet.scale x y := div_pos hd (by positivity)
  obtain ⟨F⟩ := Equi.frame Equi.moments p.toAtApex hy hp
  apply (simple_iff_upper_gap T).mpr
  linarith only [gap hm hp hs F,show 0 < 0.2*Doublet.scale x y*strain x y by positivity]

theorem right {T x y} (p : Chart T x y) (h : disk (1/4) 1.0086 x y) : SimpleSecond T := by
  apply simple_right_region p.toAtApex p.height
  let d := y^2+(x-1/2)^2+1/4
  have hd : 0 < d := by unfold d; positivity
  have hy := p.height
  have he : (large x y)^2 = (d+y)/18 := by
    rw [large,Real.sq_sqrt (by positivity)]; unfold d; ring
  have hf : (small x y)^2 = (d-y)/18 := by
    rw [small,Real.sq_sqrt (by positivity)]; unfold d; ring
  have ht : 23 * (large x y * small x y) < 3*d/18 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,he,hf]
    have h' : d ≤ 1.0086*y := h
    nlinarith only [pow_le_pow_left₀ hd.le h' 2,sq_pos_of_pos hy]
  unfold RightRegion
  linarith only [he,hf,ht]

end TriangleSimplicity.Disks
