import ShapeAnalysis.Certificates.LDL

/-! A finite generalized eigenvalue certificate using rational matrices only. -/
open Matrix Intval2Lean Intval2Lean.Quad
namespace ShapeAnalysis.Verified
variable {n : ℕ}

/-- Positive pivots in an exact factorization certify a positive definite mass. -/
theorem LDL.positive (D : LDL n) (B : Rats n n)
    (he : ∀ i j, B i j = D.entry i j) (hp : ∀ i, 0 < D.pivot i) :
    (realFactor B).PosDef := by
  have h : realFactor B = Indexed.congruence (diagonal fun i => (D.pivot i : ℝ)) D.upper :=
    Matrix.ext fun i j => (congrArg (fun q : ℚ => (q : ℝ)) (he i j)).trans (D.entry_spec i j)
  have hd : (diagonal fun i => (D.pivot i : ℝ)).PosDef :=
    posDef_diagonal_iff.mpr fun i => by exact_mod_cast hp i
  rw [h]
  exact hd.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr D.unit)

/-- Certify the ordered root of a symmetric pencil, including multiplicities. -/
theorem matrixBounds (A B : Rats n n) (i : Fin n) (b : Box) (D L U : LDL n)
    (symm : ∀ j k, A k j = A j k)
    (mass : ∀ j k, B j k = D.entry j k) (pos : ∀ j, 0 < D.pivot j)
    (lo : ∀ j k, A j k - b.lo * B j k = L.entry j k)
    (hi : ∀ j k, b.hi * B j k - A j k = U.entry j k)
    (cl : L.count ≤ i.val) (cu : U.count ≤ n - 1 - i.val) :
    Indexed.RankedEigenvalue (realFactor A) (realFactor B) i b := by
  have ha : (realFactor A).IsHermitian :=
    IsHermitian.ext fun j k => by simp only [star_trivial, realFactor, Matrix.map_apply, symm j k]
  apply Indexed.ranked_of_inertia ha (D.positive B mass pos)
  · refine le_trans (L.inertia _ ?_).le cl
    intro j k
    simp [realFactor, ← lo]
  · refine le_trans (U.inertia _ ?_).le cu
    intro j k
    simp [realFactor, ← hi]

end ShapeAnalysis.Verified
