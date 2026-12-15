import ShapeAnalysis
import Intval2Lean.IndexedSpectrum

/-! The caller supplies the matrices, their properties and the comparison proof. -/
namespace ShapeAnalysis.Verified
open Intval2Lean

variable {n : ℕ}

/-- A symmetric generalized eigenproblem with strictly positive mass. -/
structure Pencil (n : ℕ) where
  A : Reals n n
  B : Reals n n
  symmetric : A.IsHermitian
  mass : B.PosDef

/-- Same ordering and multiplicities as in Intval2Lean.Indexed.RankedEigenvalue. -/
def OrderedRoots (P : Pencil n) (v : Fin n → ℝ) : Prop :=
  Monotone v ∧ ∀ t : ℝ, (P.A - t • P.B).det = P.B.det * ∏ j, (v j - t)

/-- Enclose a continuum observable using pointwise spectral comparisons
on a parameter set. Both comparison maps must be monotone on the input box. -/
theorem enclose_of_ranked {X : Type*} {S : Set X} {J : X → ℝ}
    (P : X → Pencil n) (i : Fin n) (s : Box) (lower upper : ℝ → ℝ)
    (hl : MonotoneOn lower (Set.Icc (s.lo : ℝ) (s.hi : ℝ)))
    (hu : MonotoneOn upper (Set.Icc (s.lo : ℝ) (s.hi : ℝ)))
    (ranked : ∀ x ∈ S, Indexed.RankedEigenvalue (P x).A (P x).B i s)
    (compare : ∀ x ∈ S, ∀ v, OrderedRoots (P x) v →
      lower (v i) ≤ J x ∧ J x ≤ upper (v i)) :
    EnclosesOn S J (lower s.lo) (upper s.hi) := by
  intro x hx
  obtain ⟨v, hm, hd, hv⟩ := ranked x hx
  have hv' := (Box.holds_iff_mem_Icc _ _).mp hv
  have hb := compare x hx v ⟨hm, hd⟩
  have h := hv'.1.trans hv'.2
  exact ⟨(hl ⟨le_rfl, h⟩ hv' hv'.1).trans hb.1, hb.2.trans (hu hv' ⟨h, le_rfl⟩ hv'.2)⟩

end ShapeAnalysis.Verified
