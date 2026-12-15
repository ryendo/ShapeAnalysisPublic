import ShapeAnalysis.Applications.ScaleneTriangle.Data
import ShapeAnalysis.Certificates.TriangleProjection

/-! Closed theorems for the scalene triangle in the README. The coarse mesh
estimate uses an independent affine comparison. The sharp enclosures use
paired residual counts and do not use either mesh estimate. -/
open ShapeAnalysis.FEM.Lattice ShapeAnalysis.Verified
namespace ShapeAnalysis.ClusterCertificate.Scalene

/-- The affine image of the reference right triangle already gives 12 ≤ λ₁. -/
private theorem first_lower : 12 ≤ Triangle.eigenvalue T.frame.triangle 1 := by
  have h := (T.affine_box 1 5 t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1
  exact le_trans (by exact_mod_cast (show 12 ≤ T.affineLo 5 t by decide +kernel)) h

/-- A concrete constant, proved on the entire Dirichlet space and therefore
also on the energy-orthogonal complement of the three-node space. -/
theorem mesh_projection :
    (T.frame.p1 (enumerate 2)).ErrorBound (Real.sqrt 12)⁻¹ := by
  intro w _
  have h := SpecGeo.sharp_poincare T.frame.dom w
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12), mul_comm]
  exact (mul_le_mul_of_nonneg_right first_lower (sq_nonneg _)).trans h

/-- All three discrete levels in the figure give bounds for the Laplacian. -/
theorem mesh_bounds (i : Fin 3) :
    let μ := (T.frame.p1Pencil (enumerate 2)).values i
    Triangle.eigenvalue T.frame.triangle (ordinal i) ∈ Set.Icc (μ / (1 + μ / 12)) μ := by
  let V := T.frame.p1 (enumerate 2)
  have h := (V.ritz mesh_projection).lower i (V.ritz_pos i).le
    (((T.frame.p1Pencil (enumerate 2)).lower_iff i _).mpr le_rfl)
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12), ← div_eq_mul_inv] at h
  exact ⟨h, V.level_le_ritz i⟩

/-- Outward rounding of the two certified open intervals to twelve places. -/
theorem laplacian_bounds :
    Triangle.eigenvalue T.frame.triangle 1 ∈ Set.Ioo 12.273945473093 12.273945474019 ∧
    Triangle.eigenvalue T.frame.triangle 2 ∈ Set.Ioo 24.551219568079 24.551219569004 := by
  exact ⟨⟨lt_trans (by norm_num [Level1.lo]) Level1.checked.1,
          lt_trans Level1.checked.2 (by norm_num [Level1.hi])⟩,
         ⟨lt_trans (by norm_num [Level2.lo]) Level2.checked.1,
          lt_trans Level2.checked.2 (by norm_num [Level2.hi])⟩⟩

#intval2lean_check mesh_projection
#intval2lean_check mesh_bounds
#intval2lean_check laplacian_bounds

end ShapeAnalysis.ClusterCertificate.Scalene
