import TriangleSimplicity.EquiSums

/-! Exact evaluation of the doublet matrices. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

theorem check_s0 : mat s0 R = 0 ∧ mat s0 S = 0 ∧ mat s0 diag = 6 := by
  decide +kernel

theorem check_sx : mat sx R = 19683/800 ∧ mat sx S = -19683/400 ∧ mat sx diag = 84 := by
  decide +kernel

theorem check_sy : mat sy R = -59049/800 ∧ mat sy S = 59049/400 ∧ mat sy diag = 252 := by
  decide +kernel

theorem check_sz : mat sz R = 19683/200 ∧ mat sz S = 19683/100 ∧ mat sz diag = 336 := by
  decide +kernel

end Integral
end TriangleSimplicity.Equi
