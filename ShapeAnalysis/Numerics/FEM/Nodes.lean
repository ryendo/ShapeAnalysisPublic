import ShapeAnalysis.Numerics.FEM.Lattice
import Mathlib.Algebra.BigOperators.Intervals

/-! Enumerate all interior vertices with a certified number of degrees of freedom. -/
namespace ShapeAnalysis.FEM.Lattice
open Finset

def label (d i j : ℕ) : Label := ![(i:ℤ)-j,(j:ℤ)+1,(2:ℤ)^d-i-1]

def row (d i : ℕ) := (range i).image (label d i)

def nodes (d : ℕ) := (range (2^d-1)).biUnion (row d)

theorem mem_nodes {d : ℕ} {q : Label} : q ∈ nodes d ↔ Interior d q := by
  have h : ((2^d:ℕ):ℤ) = 2^d := by push_cast; rfl
  simp only [nodes,row,mem_biUnion,mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    constructor
    · intro k
      fin_cases k <;> simp [label] <;> omega
    simp [Fin.sum_univ_three,label]
    ring
  rintro ⟨ha,hb⟩
  rw [Fin.sum_univ_three] at hb
  have h₀ := ha 0
  have h₁ := ha 1
  have h₂ := ha 2
  refine ⟨(q 0 + q 1 - 1).toNat,by omega,(q 1 - 1).toNat,by omega,?_⟩
  funext i
  fin_cases i <;> simp [label] <;> omega

def dofs (d : ℕ) := (2^d-1)*(2^d-2)/2

theorem nodes_card (d : ℕ) : (nodes d).card = dofs d := by
  have hd : (↑(range (2^d-1)) : Set ℕ).PairwiseDisjoint (row d) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,e⟩ := mem_image.mp hy
    have he := congrFun e 2
    simp [label] at he
    omega
  rw [nodes,card_biUnion hd]
  have hr (i) : (row d i).card = i := by
    rw [row,card_image_of_injective,card_range]
    intro j k e
    have he := congrFun e 1
    simp [label] at he
    omega
  simp_rw [hr]
  rw [sum_range_id,dofs,Nat.sub_sub]

/-- The index can be a strict subset, for example to build a reduced space. -/
structure Numbering (d n : ℕ) where
  node : Fin n → Label
  interior (i) : Interior d (node i)
  injective : Function.Injective node

def Numbering.Full {d n : ℕ} (E : Numbering d n) :=
  ∀ q, Interior d q → ∃ i, E.node i = q

/-- Row-major ordering, usable in both the assembler and a proof. -/
def labels (d : ℕ) :=
  (List.range (2^d-1)).flatMap fun i => (List.range i).map (label d i)

theorem labels_set (d : ℕ) : (labels d).toFinset = nodes d := by
  ext q
  simp [labels,nodes,row]

theorem labels_length (d : ℕ) : (labels d).length = dofs d := by
  have e (n : ℕ) : ((List.range n).flatMap fun i =>
      (List.range i).map (label d i)).length = ∑ i ∈ range n, i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,sum_range_succ]; simp [ih]
  rw [labels,e,sum_range_id,dofs,Nat.sub_sub]

theorem labels_nodup (d : ℕ) : (labels d).Nodup := by
  have e := List.card_toFinset (labels d)
  rw [labels_set,nodes_card,← labels_length] at e
  have h := (List.dedup_sublist (labels d)).eq_of_length e.symm
  exact h ▸ List.nodup_dedup (labels d)

def enumerate (d : ℕ) : Numbering d (dofs d) where
  node i := (labels d).get (Fin.cast (labels_length d).symm i)
  interior i := mem_nodes.mp (by
    rw [← labels_set,List.mem_toFinset]
    exact List.get_mem _ _)
  injective := (List.nodup_iff_injective_get.mp (labels_nodup d)).comp
    (finCongr (labels_length d).symm).injective

theorem enumerate_full (d : ℕ) : (enumerate d).Full := by
  intro q h
  have hx := mem_nodes.mpr h
  rw [← labels_set,List.mem_toFinset,List.mem_iff_get] at hx
  obtain ⟨i,rfl⟩ := hx
  exact ⟨Fin.cast (labels_length d) i,rfl⟩

end ShapeAnalysis.FEM.Lattice
