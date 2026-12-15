import ShapeAnalysis.Certificates.LDL
import ShapeAnalysis.Numerics.FEM.RationalP1

/-! Rational inputs and a pair of exact sparse shifted factorizations give
a ranked Ritz enclosure and a separate enclosure on the physical triangle. -/
open Intval2Lean Matrix
namespace ShapeAnalysis.FEM.RatTriangle
open Verified ShapeAnalysis.FEM.Lattice
variable (T : RatTriangle) {d n : ℕ} (E : Numbering d n)

def lengthSq (i j : Fin 3) := (T.x i - T.x j)^2 + (T.y i - T.y j)^2

theorem diameter {D : ℚ} (h : ∀ i j, T.lengthSq i j ≤ D) (i j) :
    ‖T.frame.vertex i - T.frame.vertex j‖ ≤ Real.sqrt D := by
  apply Real.le_sqrt_of_sq_le
  have he : ‖T.frame.vertex i - T.frame.vertex j‖^2 = (T.lengthSq i j : ℝ) := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, frame, vertex, lengthSq]
  rw [he]
  exact_mod_cast h i j

def lower (a : Fin 3) (r : ℕ) (D l : ℚ) :=
  l / (1 + l * (D/4^r + (T.energy a a)⁻¹))

theorem certify (a : Fin 3) (r : ℕ) (D : ℚ) (i : Fin n) (b : Box)
    (L U : LDL n) (hd : ∀ i j, T.lengthSq i j ≤ D) (hl : 0 ≤ b.lo)
    (el : ∀ i j, T.stiffness E i j - b.lo * mass E i j = L.entry i j)
    (eu : ∀ i j, b.hi * mass E i j - T.stiffness E i j = U.entry i j)
    (cl : L.count ≤ i.val) (cu : U.count ≤ n - 1 - i.val) :
    Indexed.RankedEigenvalue (T.frame.p1Pencil E).A (T.frame.p1Pencil E).B i b ∧
    Triangle.eigenvalue T.frame.triangle (ordinal i) ∈
      Set.Icc (T.lower a r D b.lo : ℝ) (b.hi : ℝ) := by
  have lo : Indexed.negIndex ((T.frame.p1Pencil E).A - (b.lo : ℝ) •
      (T.frame.p1Pencil E).B) ≤ i.val := by
    rw [T.lower_index]
    refine le_trans (L.inertia _ ?_).le cl
    intro i j
    simp [realMatrix, ← el]
  have hi : Indexed.negIndex ((b.hi : ℝ) • (T.frame.p1Pencil E).B -
      (T.frame.p1Pencil E).A) ≤ n - 1 - i.val := by
    rw [T.upper_index]
    refine le_trans (U.inertia _ ?_).le cu
    intro i j
    simp [realMatrix, ← eu]
  refine ⟨Indexed.ranked_of_inertia (T.frame.p1Pencil E).symmetric
    (T.frame.p1Pencil E).mass i b lo hi, ?_⟩
  have h := T.frame.p1_enclosure E a r (T.diameter hd) i b (by exact_mod_cast hl) lo hi
  have hD : 0 ≤ D := le_trans (by simp [lengthSq]) (hd 0 0)
  rw [Real.sq_sqrt (by exact_mod_cast hD), ← real_inner_self_eq_norm_sq, T.inner_eq] at h
  simpa [lower] using h

end ShapeAnalysis.FEM.RatTriangle
