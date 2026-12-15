import TriangleSimplicity.MomentTrial
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

inductive Tag where
  | val
  | fst
  | snd
open Tag

def op : Tag → State →L[ℝ] H
  | val => valueZero Ω
  | fst => dir e0
  | snd => dir e1

def wt : Tag → Id → ℕ
  | val, _ => 1
  | fst, i => i.1
  | snd, i => i.2

def idx : Tag → Id → Id
  | val, i => i
  | fst, i => (i.1-1,i.2)
  | snd, i => (i.1,i.2-1)

def term (s : Tag) (i : Id) := (wt s i:ℝ) • m (idx s i).1 (idx s i).2

theorem op_atom (s : Tag) (i : Id) : op s (atom i) = delta (term s) i := by
  cases s with
  | val => simpa [op,delta,term,wt,idx] using value_atom i
  | fst => exact dx_atom i
  | snd => exact dy_atom i

def monoZ (s t : Tag) (i j : Id) : ℤ :=
  (wt s i:ℤ)*wt t j*gramZ 7 (idx s i) (idx t j)

def bubbleZ (s t : Tag) (i j : Id) :=
  delta (fun a => delta (monoZ s t a) j) i

def pairZ (s t : Tag) (A B : List ℤ) :=
  ((keys 4).map fun i => ((keys 4).map fun j => row A i*row B j*bubbleZ s t i j).sum).sum

def trial (A : List ℤ) : State := ∑ i ∈ ix 4, (row A i:ℝ) • atom i

theorem idx_mem (s : Tag) {i} (hi : i ∈ ix 7) : idx s i ∈ ix 7 := by
  rw [ix_iff] at *
  cases s <;> simp only [idx] <;> omega

theorem mono_eq (s t : Tag) {i j} (hi : i ∈ ix 7) (hj : j ∈ ix 7) :
    (monoZ s t i j:ℝ)*h = (fac 7:ℝ)*inner ℝ (term s i) (term t j) := by
  unfold monoZ term
  rw [real_inner_smul_left,real_inner_smul_right]
  push_cast
  rw [mul_assoc _ (gramZ _ _ _:ℝ) h,gram_eq (idx_mem s hi) (idx_mem t hj)]
  ring

theorem delta_eq (p : Id → ℤ) (q : Id → H) (r : H) {i} (hi : i ∈ ix 4)
    (hp : ∀ a ∈ ix 7, (p a:ℝ)*h = (fac 7:ℝ)*inner ℝ (q a) r) :
    ((delta p i:ℤ):ℝ)*h = (fac 7:ℝ)*inner ℝ (delta q i) r := by
  rw [ix_iff] at hi
  simp only [delta,Int.cast_sub,sub_mul,inner_sub_left,mul_sub]
  rw [hp _ (ix_iff.mpr (by simp only [bump]; omega)),
      hp _ (ix_iff.mpr (by simp only [bump,dxZ]; omega)),
      hp _ (ix_iff.mpr (by simp only [bump,dyZ]; omega))]

theorem bubble_eq (s t : Tag) {i j} (hi : i ∈ ix 4) (hj : j ∈ ix 4) :
    (bubbleZ s t i j:ℝ)*h = (fac 7:ℝ)*inner ℝ (op s (atom i)) (op t (atom j)) := by
  rw [op_atom,op_atom]
  apply delta_eq _ _ _ hi
  intro k hk
  rw [real_inner_comm]
  apply delta_eq _ _ _ hj
  intro l hl
  rw [real_inner_comm]
  exact mono_eq s t hk hl

open Finset in
theorem pair_eq (s t : Tag) (A B : List ℤ) :
    (pairZ s t A B:ℝ)*h = (fac 7:ℝ)*inner ℝ (op s (trial A)) (op t (trial B)) := by
  change ((∑ i ∈ ix 4, ∑ j ∈ ix 4, row A i*row B j*bubbleZ s t i j:ℤ):ℝ)*h = _
  simp only [trial,map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,Int.cast_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [Int.cast_mul,Int.cast_mul,mul_assoc _ (bubbleZ _ _ _ _:ℝ) h,bubble_eq s t hj hi]
  ring

end TriangleSimplicity.Moments
