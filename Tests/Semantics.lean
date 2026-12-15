import ShapeAnalysisAll
import TriangleSimplicity.Theorem
import Intval2Lean.Audit

/-! A small set of entry points for the mathematical review in docs/semantics.md. -/
open ShapeAnalysis SpectralGeometry SpectralGeometry.Sobolev
#print EuclideanDomain
#print graph
#print zeroGraph
#print valueZero
#print gradZero
#check poincare
#check compact_zero
#print SpecGeo.problem
#print SpecGeo.level
#check SpecGeo.valid
#print variationalRayleighQuotient
#print variationalEigenvalueAt
#print variationalEigenspace
#check CompactVariationalEigenproblem.level_le_iff
#check CompactVariationalEigenproblem.level_lt_iff

#print Intval2Lean.Indexed.RankedEigenvalue
#print Verified.ordinal
#print Verified.Conforming.ErrorBound
#check Verified.flux_count
#print Pentagon.region
#print Pentagon.eigenvalue
#check Pentagon.mesh_projection
#check Pentagon.ritz_second
#check Pentagon.laplacian_bounds
#print axioms Pentagon.laplacian_bounds
#print TriangleSimplicity.SimpleSecond
#print TriangleSimplicity.Gaps
#check SpecGeo.IsolatedLevel.affine_expansion
#check FEM.RightTriangles.exists_minimizer
#print ClassifiesOn
#print MinimizesUpTo

#intval2lean_check Pentagon.mesh_bounds
#intval2lean_check Pentagon.laplacian_bounds
#intval2lean_check ClusterCertificate.Scalene.laplacian_bounds
#intval2lean_check TriangleSimplicity.second_dirichlet_eigenvalue_is_simple
#intval2lean_check SpecGeo.IsolatedLevel.affine_expansion
#intval2lean_check FEM.RightTriangles.exists_minimizer
#intval2lean_check Rectangles.recover
#intval2lean_check Rectangles.square
