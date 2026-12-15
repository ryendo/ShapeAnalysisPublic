import ShapeAnalysis.Certificates.ProjectionLimit
import ShapeAnalysis.Applications.ReferenceTriangle.QuarticAccuracy
import ShapeAnalysis.Applications.RightTriangles.RightBands

/-! Check the continuous spectrum, repeated levels, trial errors and transport. -/
open ShapeAnalysis ShapeAnalysis.FEM Real SpectralGeometry
namespace ShapeAnalysis.Tests
open Reference

theorem first_three :
    Triangle.firstThree frame.triangle = (5*π^2/9,10*π^2/9,13*π^2/9) := by
  rw [Triangle.firstThree,Sine.exact_first,Sine.exact_second,Sine.exact_third]

theorem collision :
    inner ℝ (Sine.vec 8 1) (Sine.vec 7 4) = 0 ∧
    Triangle.eigenvalue frame.triangle 19 = Triangle.eigenvalue frame.triangle 20 :=
  ⟨Sine.orthogonal (by decide) (by decide) (by decide) (by decide) (by decide),
    ((Sine.double_65 19).mpr (by decide)).trans ((Sine.double_65 20).mpr (by decide)).symm⟩

/-- The same eigenvalue cannot occupy the second rank in the first shape
and the third rank in another shape in this cell. -/
theorem separate_ranks {s t : RightTriangles.Scales}
    (hs : s ∈ RightTriangles.cell 1 (11/10)) (ht : t ∈ RightTriangles.cell 1 (11/10)) :
    Triangle.eigenvalue (RightTriangles.shape s) 2 <
      Triangle.eigenvalue (RightTriangles.shape t) 3 :=
  (RightTriangles.low_gaps (by norm_num) (by norm_num) (by norm_num) hs ht).2.1

/-- The uniform correction cannot converge to zero with three trial degrees
of freedom. This quantitative version holds from depth five onwards. -/
theorem mesh_limit {d : ℕ} (hd : 5 ≤ d) {K : ℝ} (hk : 0 ≤ K)
    (hg : (K • (frame.grid d).mass - (corrected Quartic.conforming.some d).gram).PosSemidef) :
    7/200 < K := by
  have h := correction_floor Quartic.conforming.some d hk hg
  have he : 18/(4:ℝ)^d ≤ 18/(4:ℝ)^5 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (pow_le_pow_right₀ (by norm_num) hd)
  have hl : 7/200 + 18/(4:ℝ)^5 < 9 / (17*π^2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2]
  linarith only [he,hl,h]

end ShapeAnalysis.Tests

#intval2lean_check ShapeAnalysis.SineCount.mem_pairs
#intval2lean_check ShapeAnalysis.SineCount.card
#intval2lean_check ShapeAnalysis.SineCount.radiusSq_eq_iff
#intval2lean_check ShapeAnalysis.SpecGeo.ModeFamily.count
#intval2lean_check ShapeAnalysis.SpecGeo.ModeFamily.exists_energy
#intval2lean_check ShapeAnalysis.SpecGeo.ModeFamily.level_eq_iff
#intval2lean_check ShapeAnalysis.FEM.weak_of_classical
#intval2lean_check ShapeAnalysis.FEM.ClosedDomain.agrees
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.pair_factor
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.solution
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.separates
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.total
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.orthogonal
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.common_norm
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.level_le_iff
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.exact_level
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.exact_iff
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.exact_second
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.exact_third
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.exact_fourth
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.double_65
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.exact_1025
#intval2lean_check ShapeAnalysis.FEM.Reference.ratios
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.bands
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.inferred_scale
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.low_gaps
#intval2lean_check ShapeAnalysis.Verified.Conforming.error_floor
#intval2lean_check ShapeAnalysis.FEM.Reference.correction_floor
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.ranked_error
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.eigenfunction_error
#intval2lean_check ShapeAnalysis.Tests.first_three
#intval2lean_check ShapeAnalysis.Tests.collision
#intval2lean_check ShapeAnalysis.Tests.separate_ranks
#intval2lean_check ShapeAnalysis.Tests.mesh_limit
