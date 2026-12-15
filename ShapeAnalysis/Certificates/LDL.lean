import ShapeAnalysis.Certificates.Inertia

/-! Exact sparse rational LDL certificates. Only the intersection of two
column supports contributes to an entry. The diagonal may contain zeros. -/
open Matrix Intval2Lean
namespace ShapeAnalysis.Verified
variable {n : ℕ}

structure LDL (n : ℕ) where
  support : Fin n → Finset (Fin n)
  weight : Fin n → Fin n → ℚ
  pivot : Fin n → ℚ

namespace LDL
variable (C : LDL n)

def column (j : Fin n) := insert j (C.support j)

def factor (i j : Fin n) : ℚ :=
  if i = j then 1 else if i < j ∧ i ∈ C.support j then C.weight i j else 0

def entry (i j : Fin n) : ℚ :=
  ∑ k ∈ C.column i ∩ C.column j, C.factor k i * C.pivot k * C.factor k j

def count := (Finset.univ.filter fun i => C.pivot i < 0).card

noncomputable def upper : Reals n n := Matrix.of fun i j => (C.factor i j : ℝ)

theorem unit : IsUnit C.upper := by
  have hu : C.upper.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [upper, factor, h.ne', h.not_gt]
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hu]
  simp [upper, factor]

theorem support_spec {i j : Fin n} (h : i ∉ C.column j) : C.factor i j = 0 := by
  simp only [column, Finset.mem_insert, not_or] at h
  simp [factor, h.1, h.2]

theorem entry_spec (i j : Fin n) : (C.entry i j : ℝ) =
    Indexed.congruence (diagonal fun k => (C.pivot k : ℝ)) C.upper i j := by
  rw [Indexed.congruence, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
  simp only [entry, Rat.cast_sum, Rat.cast_mul, mul_diagonal, transpose_apply, upper, of_apply]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro k _ hk
  simp only [Finset.mem_inter,not_and] at hk
  by_cases h : k ∈ C.column i
  · rw [C.support_spec (hk h)]; simp
  · rw [C.support_spec h]; simp

theorem inertia (A : Reals n n) (h : ∀ i j, A i j = (C.entry i j : ℝ)) :
    Indexed.negIndex A = C.count := by
  have he : A = Indexed.congruence (diagonal fun k => (C.pivot k : ℝ)) C.upper :=
    Matrix.ext fun i j => (h i j).trans (C.entry_spec i j)
  rw [he, Indexed.neg_congruence _ _ C.unit, Indexed.neg_diagonal, count,
    ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

end LDL
end ShapeAnalysis.Verified
