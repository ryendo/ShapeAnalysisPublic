import ShapeAnalysis.Optimization.Problem
import ShapeAnalysis.Inverse.Identification
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic

/-! Assembly of local proofs into global assertions. -/
namespace ShapeAnalysis

variable {X Y ι : Type*} {S : Set X} {R : Setoid X} {cell : ι → Set X}

/-- Cells may overlap and may contain infeasible parameters. -/
def Covers (S : Set X) (cell : ι → Set X) : Prop :=
  ∀ x ∈ S, ∃ i, x ∈ cell i

/-- A pointwise assertion on every member of a set, including its endpoints. -/
def EnclosesOn (S : Set X) (f : X → ℝ) (lo hi : ℝ) : Prop :=
  Set.MapsTo f S (Set.Icc lo hi)

/-- A region containing equality cases needs a local analytic argument.
Other regions may be discharged by a uniform lower bound. -/
theorem minimizesUpTo_of_cover {J : X → ℝ} {a : X} {u : ℝ}
    (ha : a ∈ S) (hinv : InvariantOn S R J) (upper : J a ≤ u)
    (cover : Covers S cell)
    (pieces : ∀ i, (∀ x ∈ S ∩ cell i, ¬R.r x a → J a < J x) ∨
      ∃ l, u < l ∧ ∀ x ∈ S ∩ cell i, l ≤ J x) :
    MinimizesUpTo S R J a := by
  apply minimizesUpTo_of_strict ha hinv
  intro x hx hne
  obtain ⟨i, hi⟩ := cover x hx
  rcases pieces i with localProof | ⟨l, gap, lower⟩
  · exact localProof x ⟨hx, hi⟩ hne
  · exact lt_of_le_of_lt upper (lt_of_lt_of_le gap (lower x ⟨hx, hi⟩))

/-- A single real-valued statistic of the observed data distinguishes two
regions whenever its two closed enclosures have a strict gap. -/
theorem separate {A B : Set X} {F : X → Y} (read : Y → ℝ)
    {l u l' u' : ℝ} (left : EnclosesOn A (read ∘ F) l u)
    (right : EnclosesOn B (read ∘ F) l' u') (gap : u < l' ∨ u' < l)
    {x y : X} (hx : x ∈ A) (hy : y ∈ B) : F x ≠ F y := by
  intro he
  have hv : (read ∘ F) x = (read ∘ F) y := congrArg read he
  have h := left hx
  rw [hv] at h
  rcases gap with hgap | hgap
  · exact (not_lt_of_ge ((right hy).1.trans h.2)) hgap
  · exact (not_lt_of_ge (h.1.trans (right hy).2)) hgap

/-- Cover the whole pair space, including pairs in the same cell. A local
uniqueness theorem can handle nearby pairs. Far pairs can use different
statistics of the same observation. -/
theorem identifiesOn_of_cover {F : X → Y} (cover : Covers S cell)
    (pairs : ∀ i j, (∀ x ∈ S ∩ cell i, ∀ y ∈ S ∩ cell j, F x = F y → R.r x y) ∨
      ∃ (read : Y → ℝ) (l u l' u' : ℝ), EnclosesOn (S ∩ cell i) (read ∘ F) l u ∧
        EnclosesOn (S ∩ cell j) (read ∘ F) l' u' ∧ (u < l' ∨ u' < l)) :
    IdentifiesOn S R F := by
  intro x y hx hy he
  obtain ⟨i, hi⟩ := cover x hx
  obtain ⟨j, hj⟩ := cover y hy
  rcases pairs i j with localProof | ⟨read, _, _, _, _, left, right, gap⟩
  · exact localProof x ⟨hx, hi⟩ y ⟨hy, hj⟩ he
  · exact (separate read left right gap ⟨hx, hi⟩ ⟨hy, hj⟩ he).elim

end ShapeAnalysis
