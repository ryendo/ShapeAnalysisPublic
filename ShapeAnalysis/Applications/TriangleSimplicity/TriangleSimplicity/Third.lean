import TriangleSimplicity.Flatten
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Slices
open Collapse
variable {T : Triangle} {x y : ℝ}

variable (B : ℝ)

private theorem formula {d : ℝ} (hd : 0 < d) (h : d^3 = (2*y)^2)
    (a b m : ℝ) :
    (d/2)^2 * ((a^2+b^2) - 4*(π^2/(2*y)^2 + B/d^2)*m^2) =
      (d/2*a)^2 + (1/d)*((y*b)^2 - π^2*m^2) - B*m^2 := by
  rw [← h]
  have he : y^2 = d^3/4 := by linarith only [h]
  rw [mul_pow y b,he]
  field_simp
  ring

theorem slice_eq (p : Chart T x y) (f : Test (domain T)) (r : ℝ) :
    slice x y (defect B y f) r =
      Fibre.sqInt (dx x y f r) + (Fibre.sqInt (deriv (u x y f r))-π^2*Fibre.sqInt (u x y f r))/delta y -
        B*Fibre.sqInt (u x y f r) := by
  let a := dx x y f r
  let b := deriv (u x y f r)
  let m := u x y f r
  have eq (v) : defect B y f (atPoint x y r v) =
      (a v)^2 + (1/delta y)*((b v)^2 - π^2*(m v)^2) - B*(m v)^2 := by
    unfold a b m defect
    rw [diff_y,Reference.norm_proj]
    exact formula B (delta_pos p.height) (delta_cube p.height) _ _ _
  have ha : IntervalIntegrable (fun v => a v^2) volume 0 1 :=
    ((section_cont (continuous_dx x y f) r).pow 2).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun v => b v^2) volume 0 1 :=
    (((smooth_u x y f r).continuous_deriv (by simp)).pow 2).intervalIntegrable _ _
  have hm : IntervalIntegrable (fun v => m v^2) volume 0 1 :=
    ((smooth_u x y f r).continuous.pow 2).intervalIntegrable _ _
  unfold slice Fibre.sqInt Fibre.integral
  simp_rw [eq]
  erw [intervalIntegral.integral_sub (ha.add ((hb.sub (hm.const_mul (π^2))).const_mul
    (1/delta y))) (hm.const_mul B),intervalIntegral.integral_add ha
    ((hb.sub (hm.const_mul (π^2))).const_mul (1/delta y)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hb (hm.const_mul (π^2)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [a,b,m,mul_one,div_eq_inv_mul]

end TriangleSimplicity.Slices
