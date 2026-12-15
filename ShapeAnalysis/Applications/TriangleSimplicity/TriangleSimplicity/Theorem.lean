import TriangleSimplicity.MomentCertified

/-! The second Dirichlet eigenvalue is simple on every non-equilateral triangle. -/
open ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry
namespace TriangleSimplicity

/-- One lower bound for every normalized non-equilateral triangle. -/
theorem normalized_gap {T : Triangle} {x y : ℝ} (p : Chart T x y) :
    0 < 1/4-y^2/3 ∧ 1/4-y^2/3 ≤ (Collapse.delta y)^2 * (eigenvalue T 3 - eigenvalue T 2) :=
  Moments.height_gap Moments.pentagon p

/-- Explicit bounds for normalized triangles in the middle region. -/
theorem middle_bounds {T : Triangle} {x y : ℝ} (p : Chart T x y) (hl : 0.3247 < y)
    (hu : y^2+(x-0.75)^2 ≤ 0.6625) :
    eigenvalue T 2 ≤ 80+(30.7+80*(x-0.75)^2)/y^2 ∧
    80+(30.75+80*(x-0.75)^2)/y^2 ≤ eigenvalue T 3 :=
  Moments.middle Moments.pentagon p hl hu

/-- Both gaps for the ordered spectrum, counting multiplicities. -/
theorem strict_gaps (T : Triangle) (h : ¬ T.Equilateral) :
    eigenvalue T 1 < eigenvalue T 2 ∧ eigenvalue T 2 < eigenvalue T 3 :=
  (simple_iff T).mp (Moments.main Moments.pentagon T h)

/-- The real weak Dirichlet eigenspace at the second ordered eigenvalue
of the open triangle has dimension one. -/
theorem second_dirichlet_eigenvalue_is_simple (T : Triangle) (h : ¬ T.Equilateral) :
    Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) (eigenvalue T 2)) = 1 :=
  Moments.main Moments.pentagon T h

theorem main : MainStatement := second_dirichlet_eigenvalue_is_simple

end TriangleSimplicity
