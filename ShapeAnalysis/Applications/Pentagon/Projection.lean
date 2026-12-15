import ShapeAnalysis.Applications.Pentagon.Mesh
import ShapeAnalysis.Applications.Pentagon.Matrix
import ShapeAnalysis.Applications.Pentagon.Parent

/-! Both the ordered Ritz value and the projection estimate on the pentagon. -/
open ShapeAnalysis.FEM ShapeAnalysis.FEM.Lattice ShapeAnalysis.Verified Intval2Lean
namespace ShapeAnalysis.Pentagon

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem entries (i j : Fin 3) :
    T.stiffness E i j = ![![58,-13,-12], ![-13,58,-4], ![-12,-4,58]] i j / 128 ∧
    RatTriangle.mass E i j = (if i = j then 6 else 1) / 96 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem ritz_second :
    (T.frame.p1Pencil E).values 1 ∈ Set.Icc (9748091/1048576) (2437023/262144) := by
  have H := (T.certify E 0 0 25 MatrixCertificate.i MatrixCertificate.b
    MatrixCertificate.L MatrixCertificate.U
    (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by decide +kernel) (by decide +kernel)).1
  have h := ((T.frame.p1Pencil E).ranked_iff _ _).mp H
  simpa [Box.Holds, MatrixCertificate.b, MatrixCertificate.i, Set.mem_Icc] using h

theorem first_lower : 2.9 ≤ eigenvalue 1 :=
  le_trans (le_trans (by norm_num [ClusterCertificate.Parent.Level1.lo])
    ClusterCertificate.Parent.Level1.checked.1.le) (compare 1)

theorem exterior : 7.3 ≤ eigenvalue 3 :=
  le_trans (le_trans (by norm_num [ClusterCertificate.Parent.Level3.lo])
    ClusterCertificate.Parent.Level3.checked.1.le) (compare 3)

theorem mesh_projection : space.ErrorBound (Real.sqrt 2.9)⁻¹ := by
  intro w _
  have h := SpecGeo.sharp_poincare Ω w
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2.9), mul_comm]
  exact (mul_le_mul_of_nonneg_right first_lower (sq_nonneg _)).trans h

theorem mesh_bounds (i : Fin 3) :
    let μ := (T.frame.p1Pencil E).values i
    eigenvalue (ordinal i) ∈ Set.Icc (μ / (1 + μ / 2.9)) μ := by
  have h := (space.ritz mesh_projection).lower i (space.ritz_pos i).le
    (((T.frame.p1Pencil E).lower_iff i _).mpr le_rfl)
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2.9), ← div_eq_mul_inv] at h
  exact ⟨h, space.level_le_ritz i⟩

#intval2lean_check entries
#intval2lean_check ritz_second
#intval2lean_check mesh_projection
#intval2lean_check mesh_bounds

end ShapeAnalysis.Pentagon
