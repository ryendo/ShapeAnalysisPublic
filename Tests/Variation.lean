import ShapeAnalysis.Applications.EquilateralSplitting
import ShapeAnalysis.Applications.Pentagon.Variation
import Intval2Lean.Audit

/-! Check the ordered levels, their error estimates and both closed examples. -/
open ShapeAnalysis.SpecGeo.Motion ShapeAnalysis

#intval2lean_check splitting
#intval2lean_check splitting_left
#intval2lean_check differentiable_iff
#intval2lean_check splitting_error
#intval2lean_check split_interval
#intval2lean_check second_branch
#intval2lean_check simple_second
#intval2lean_check cubic
#intval2lean_check centered
#intval2lean_check second_interval
#intval2lean_check EquilateralSplitting.crossing
#intval2lean_check EquilateralSplitting.doublet
#intval2lean_check EquilateralSplitting.finite_error
#intval2lean_check Pentagon.dilation_curvature
#intval2lean_check Pentagon.centered_error

#print axioms splitting
#print axioms simple_second
#print axioms EquilateralSplitting.doublet
#print axioms Pentagon.dilation_curvature

#check splitting_error
#check splitting_left
#check second_branch
#check second_interval

namespace ShapeAnalysis.Tests
open TriangleSimplicity.Equi EquilateralSplitting

/-- Quantitative separation over a whole interval of nonzero step sizes. -/
theorem doublet_gap {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/200) :
    19.29*t ≤ eigen Ω stretch 3 t - eigen Ω stretch 2 t := by
  obtain ⟨lo,hi⟩ := finite_error ht (by linarith)
  have h : 19.29 ≤ (eigen Ω stretch 3 t - eigen Ω stretch 2 t) / t := by
    rw [show eigen Ω stretch 3 t - eigen Ω stretch 2 t =
      (eigen Ω stretch 3 t - TriangleSimplicity.Doublet.level) -
      (eigen Ω stretch 2 t - TriangleSimplicity.Doublet.level) by ring,sub_div]
    linarith only [(abs_le.mp lo).2,(abs_le.mp hi).1,hu]
  exact (le_div_iff₀ ht).mp h

/-- Truncation error only. The three level values here are the exact levels. -/
theorem pentagon_step (A : Plane →L[ℝ] Plane) (ha : ‖A‖ ≤ 1) :
    let t : ℝ := 10^(-12 : ℤ)
    let f := eigen Pentagon.Ω A 1
    |(f t - 2*f 0 + f (-t))/t^2 - deriv (deriv f) 0| ≤ 0.000001335096 := by
  dsimp only
  rw [eigen_zero]
  exact (Pentagon.centered_error A ha (by norm_num) (by norm_num)).trans (by norm_num)

#intval2lean_check doublet_gap
#intval2lean_check pentagon_step
end ShapeAnalysis.Tests
