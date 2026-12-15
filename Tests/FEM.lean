import ShapeAnalysis.Numerics.FEM.TriangleFan
import ShapeAnalysis.Optimization.RightMinimum

/-! Exercise the numerical interval and both cells with explicit witnesses. -/
open ShapeAnalysis ShapeAnalysis.FEM
namespace ShapeAnalysis.Tests

/-- The rational interval strictly separates the physical value from zero. -/
theorem first_interval :
    0 < Triangle.eigenvalue Reference.frame.triangle 1 ∧
    Triangle.eigenvalue Reference.frame.triangle 1 ≤ 8 :=
  ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 32/9) Reference.enclosure.1, Reference.enclosure.2⟩

open RightTriangles

noncomputable def smallSample : Scales := ![⟨1, by norm_num⟩, ⟨6/5, by norm_num⟩]
noncomputable def largeSample : Scales := ![⟨3, by norm_num⟩, ⟨2, by norm_num⟩]

theorem gap_at_endpoints : first largeSample + 38/81 ≤ first smallSample := by
  apply RightTriangles.gap
  · intro i
    fin_cases i <;> norm_num [smallSample]
  · intro i
    fin_cases i <;> norm_num [largeSample]

noncomputable def thinSample : Scales := ![⟨1/3, by norm_num⟩, ⟨3, by norm_num⟩]

/-- At the threshold, equality in the short-side bound still gives strict
spectral separation because the other direction contributes positive energy. -/
theorem same_area_strict :
    Triangle.area (shape thinSample) = Triangle.area (shape unit) ∧ first unit < first thinSample :=
  separate_fixed (i := 0) (by norm_num [fixed, factor, thinSample]) le_rfl

end ShapeAnalysis.Tests

#intval2lean_check ShapeAnalysis.FEM.Frame.independent
#intval2lean_check ShapeAnalysis.FEM.Frame.cover
#intval2lean_check ShapeAnalysis.FEM.Frame.disjoint
#intval2lean_check ShapeAnalysis.FEM.Frame.height_on_element
#intval2lean_check ShapeAnalysis.FEM.Tent.realization
#intval2lean_check ShapeAnalysis.FEM.Frame.assembly
#intval2lean_check ShapeAnalysis.FEM.Frame.conforming
#intval2lean_check ShapeAnalysis.Triangle.centroid_upper
#intval2lean_check ShapeAnalysis.FEM.Reference.matrices
#intval2lean_check ShapeAnalysis.FEM.Reference.nodal_function
#intval2lean_check ShapeAnalysis.FEM.Reference.ritz_enclosure
#intval2lean_check ShapeAnalysis.FEM.Reference.enclosure
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.mem_region
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.bounds
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.gap
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.distinguish
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.exclude
#intval2lean_check ShapeAnalysis.Tests.first_interval
#intval2lean_check ShapeAnalysis.Tests.gap_at_endpoints
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.area
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.strip_lower
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.localize
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.separate_fixed
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.continuous_level
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.exists_minimizer
#intval2lean_check ShapeAnalysis.Tests.same_area_strict
