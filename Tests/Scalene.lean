import ShapeAnalysis.Applications.ScaleneTriangle

/-! Check the two area-normalized matrices displayed in the README. -/
namespace ShapeAnalysis.Tests
open FEM FEM.Lattice ClusterCertificate.Scalene

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem scalene_entries (i j : Fin 3) :
    T.stiffness (enumerate 2) i j =
      ![![16076202,-4038101,-3998000], ![-4038101,16076202,-2000],
        ![-3998000,-2000,16076202]] i j / 8080200 ∧
    RatTriangle.mass (enumerate 2) i j = (if i = j then 6 else 1) / 96 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

#intval2lean_check scalene_entries
#intval2lean_check Frame.projection_error
#intval2lean_check Frame.energyProjection
#intval2lean_check Frame.projection_bounds
#print axioms mesh_projection
#print axioms mesh_bounds
#print axioms laplacian_bounds

end ShapeAnalysis.Tests
