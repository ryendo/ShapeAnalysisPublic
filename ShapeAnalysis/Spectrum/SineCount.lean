import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Integer counting for the chamber 0 < n < m. Each pair contributes once,
including when other pairs have the same sum of squares. -/
namespace ShapeAnalysis.SineCount
open Finset

def width (N m : ℕ) := min (m-1) (Nat.sqrt (N-m^2))

def row (N m : ℕ) : Finset (ℕ × ℕ) :=
  (range (width N m)).image (fun j => (m,j+1))

def pairs (N : ℕ) := (range (Nat.sqrt N + 1)).biUnion (row N)

theorem mem_pairs {N m n : ℕ} :
    (m,n) ∈ pairs N ↔ (0 < n ∧ n < m) ∧ m^2+n^2 ≤ N := by
  simp only [pairs,row,mem_biUnion,mem_range,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,j,hj,rfl,rfl⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hj
    have e := Nat.le_sqrt'.mp (show j+1 ≤ Nat.sqrt (N-a^2) from h₂)
    have f := Nat.le_sqrt'.mp (show a ≤ N.sqrt by omega)
    omega
  rintro ⟨⟨hn,hm⟩,he⟩
  have h := Nat.le_sqrt'.mpr (show m^2 ≤ N by omega)
  have e := Nat.le_sqrt'.mpr (show n^2 ≤ N-m^2 by omega)
  exact ⟨m,by omega,n-1,lt_min_iff.mpr ⟨by omega,by omega⟩,rfl,by omega⟩

/-- The counting function uses one integer square root per row. -/
def count (N : ℕ) : ℕ := ∑ m ∈ range (Nat.sqrt N + 1), width N m

theorem card (N : ℕ) : (pairs N).card = count N := by
  have hd : (↑(range (Nat.sqrt N + 1)) : Set ℕ).PairwiseDisjoint (row N) := by
    intro a _ b _ h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    exact h (congrArg Prod.fst e.symm)
  rw [pairs,card_biUnion hd,count]
  apply sum_congr rfl
  intro m _
  rw [row,card_image_of_injective,card_range]
  intro i j e
  exact Nat.succ.inj (congrArg Prod.snd e)

theorem monotone : Monotone count := by
  intro m n h
  rw [← card,← card]
  apply card_le_card
  rintro ⟨i,j⟩ hx
  exact mem_pairs.mpr ⟨(mem_pairs.mp hx).1,(mem_pairs.mp hx).2.trans h⟩

theorem unbounded (k : ℕ) : ∃ N, k ≤ count N := by
  refine ⟨(k+1)^2+1,?_⟩
  let f (i : ℕ) := ((i+2,1) : ℕ × ℕ)
  have hf : Function.Injective f := by
    intro i j e
    exact Nat.add_right_cancel (congrArg Prod.fst e)
  have hi : (range k).image f ⊆ pairs ((k+1)^2+1) := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    have he := Nat.pow_le_pow_left (show i+2 ≤ k+1 by have := mem_range.mp h; omega) 2
    exact mem_pairs.mpr ⟨⟨by decide,by omega⟩,by simpa using he⟩
  simpa only [card_image_of_injective _ hf,card_range,card] using card_le_card hi

/-- The smallest squared radius containing k ordered pairs. -/
def radiusSq (k : ℕ) : ℕ := Nat.find (unbounded k)

theorem radiusSq_le_iff {k N : ℕ} : radiusSq k ≤ N ↔ k ≤ count N :=
  ⟨fun e => (Nat.find_spec (unbounded k)).trans (monotone e),Nat.find_min' (unbounded k)⟩

theorem radiusSq_eq_iff {k N : ℕ} (hk : 0 < k) :
    radiusSq k = N ↔ count (N-1) < k ∧ k ≤ count N := by
  have hz : count 0 = 0 := by decide
  rw [← not_le,← radiusSq_le_iff, ← radiusSq_le_iff]
  have e : ¬ radiusSq k ≤ 0 := by rw [radiusSq_le_iff,hz]; omega
  omega

end ShapeAnalysis.SineCount
