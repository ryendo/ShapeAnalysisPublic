import ShapeAnalysis.Numerics.FEM.Mesh
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Integer labels for the vertices of a uniformly refined triangular grid. -/
namespace ShapeAnalysis.FEM

/-- First quarter and remaining address in the subdivision tree. -/
def Frame.address (n : ℕ) : Fin (4^(n+1)) ≃ Option (Fin 3) × Fin (4^n) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (finSuccEquiv 3) (Equiv.refl _)))

namespace Lattice

abbrev Label := Fin 3 → ℤ

def Interior (d : ℕ) (q : Label) : Prop :=
  (∀ i, 0 < q i) ∧ ∑ i, q i = 2^d

instance (d : ℕ) (q : Label) : Decidable (Interior d q) := by
  unfold Interior
  infer_instance

def unit (i : Fin 3) : Label := fun j => if j = i then 1 else 0

/-- One step into a child chart. Labels outside the child are allowed. -/
def child (d : ℕ) (q : Label) : Option (Fin 3) → Label
  | none => fun i => 2^d - q i
  | some j => fun i => q i - if i = j then 2^d else 0

def localLabel : (d : ℕ) → Fin (4^d) → Label → Label
  | 0, _, q => q
  | d+1, j, q => localLabel d ((Frame.address d j).2) (child d q (Frame.address d j).1)

theorem child_sum {d : ℕ} {q : Label} (h : ∑ i, q i = 2^(d+1)) (k : Option (Fin 3)) :
    ∑ i, child d q k i = 2^d := by
  cases k <;> simp [child,Finset.sum_sub_distrib,h,pow_succ] <;> ring

theorem local_sum {d : ℕ} {q : Label} (h : ∑ i, q i = 2^d) (j : Fin (4^d)) :
    ∑ i, localLabel d j q i = 1 := by
  induction d generalizing q with
  | zero => simpa [localLabel] using h
  | succ d ih => exact ih (child_sum h _) _

def pick (q : Label) : Option (Fin 3) :=
  if q = unit 0 then some 0 else if q = unit 1 then some 1 else
    if q = unit 2 then some 2 else none

@[simp] theorem pick_unit (i : Fin 3) : pick (unit i) = some i := by
  fin_cases i <;> decide

theorem pick_some {q : Label} {i} : pick q = some i ↔ q = unit i := by
  constructor
  · unfold pick
    split_ifs <;> intro e <;> cases e <;> assumption
  rintro rfl
  exact pick_unit i

theorem bad_of_none {q : Label} (h : ∑ i, q i = 1) (hn : pick q = none) :
    ∃ i, q i ≤ -1 ∨ 2 ≤ q i := by
  by_contra! he
  rw [Fin.sum_univ_three] at h
  have a : q = unit 0 ∨ q = unit 1 ∨ q = unit 2 := by
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    simp only [funext_iff,Fin.forall_fin_succ,unit]
    simp
    omega
  rcases a with rfl|rfl|rfl <;> simp at hn

def slot (d : ℕ) (j : Fin (4^d)) (q : Label) := pick (localLabel d j q)

/-- Contributions are zero if either global node is absent from the element. -/
def entry {R : Type*} [Zero R] (M : Fin 3 → Fin 3 → R) :
    Option (Fin 3) → Option (Fin 3) → R
  | some i, some j => M i j
  | _, _ => 0

def assemble {R : Type*} [AddCommMonoid R] (d : ℕ) (M : Fin 3 → Fin 3 → R)
    (p q : Label) := ∑ j, entry M (slot d j p) (slot d j q)

end Lattice
end ShapeAnalysis.FEM
