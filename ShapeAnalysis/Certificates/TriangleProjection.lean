import ShapeAnalysis.Certificates.TriangleRate

/-! Projection and eigenvalue bounds for the full P1 mesh, with all mesh
and regularity obligations discharged for every nondegenerate triangle. -/
noncomputable section
open ShapeAnalysis.Verified ShapeAnalysis.FEM.Lattice
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

/-- Maximum edge length in the original coordinates. -/
def longestEdge : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ij : Fin 3 × Fin 3 =>
    ‖F.vertex ij.1 - F.vertex ij.2‖

/-- An explicit admissible constant at depth d, computed from the triangle. -/
def projectionConstant (d : ℕ) : ℝ :=
  Real.sqrt (F.p1Cost F.longestEdge / 4^d)

theorem projection_error (d : ℕ) :
    (F.p1 (enumerate d)).ErrorBound (F.projectionConstant d) := by
  apply F.p1_projection_rate (enumerate_full d)
  intro i j
  exact Finset.le_sup' (fun ij : Fin 3 × Fin 3 => ‖F.vertex ij.1 - F.vertex ij.2‖)
    (Finset.mem_univ (i,j))

/-- The energy projection, including orthogonality and the L² error estimate. -/
def energyProjection (d : ℕ) :
    (F.p1 (enumerate d)).Projection (F.projectionConstant d) :=
  (F.p1 (enumerate d)).ritz (F.projection_error d)

/-- The two-sided estimate for every represented rank, with multiplicity. -/
theorem projection_bounds (d : ℕ) (i : Fin (dofs d)) :
    let μ := (F.p1Pencil (enumerate d)).values i
    Triangle.eigenvalue F.triangle (ordinal i) ∈
      Set.Icc (μ / (1 + μ * F.projectionConstant d ^ 2)) μ := by
  let V := F.p1 (enumerate d)
  exact ⟨(F.energyProjection d).lower i (V.ritz_pos i).le
    (((F.p1Pencil (enumerate d)).lower_iff i _).mpr le_rfl), V.level_le_ritz i⟩

end ShapeAnalysis.FEM.Frame
