import TriangleSimplicity.EdgeUpper
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open Grid Lattice Verified

def coordQ (i : ℕ) : ℚ := i / (Grid.D:ℚ)

theorem coord_cast (i) : (coordQ i : ℝ) = coord i := by
  simp [coordQ,coord]

def corner (i a : ℕ) (h : 0 < i*a) : RatTriangle where
  x := ![1,0,coordQ i]
  y := ![0,0,coordQ i * coordQ a]
  valid := by
    have hi : 0 < (i:ℚ) := by exact_mod_cast (Nat.pos_of_mul_pos_right h)
    have ha : 0 < (a:ℚ) := by exact_mod_cast (Nat.pos_of_mul_pos_left h)
    have h' : coordQ i * coordQ a ≠ 0 := by unfold coordQ Grid.D; positivity
    simp [orientedDet]
    apply ne_of_eq_of_ne _ (neg_ne_zero.mpr h')
    ring

theorem corner_apex (i a : ℕ) (h : 0 < i*a) :
    AtApex (corner i a h).frame.triangle (coord i) (coord i * coord a) := by
  constructor
  · change (corner i a h).vertex 0 = _
    simp [RatTriangle.vertex,corner,Reference.point]
  · change (corner i a h).vertex 1 = _
    simp [RatTriangle.vertex,corner,Reference.point]
  · change (corner i a h).vertex 2 = _
    simp [RatTriangle.vertex,corner,Reference.point,coord_cast]

/-- A pair of rational tests, with separate lattice depths, orderings and factors.
Only upper trial nodes have to be interior. -/
structure Data where
  du : ℕ
  nu : ℕ
  P : Numbering du nu
  U : LDL nu
  dl : ℕ
  nl : ℕ
  E : Fin nl → Link dl
  L : LDL nl
  h : ℚ
  c : ℚ
  u : ℚ
  l : ℚ

def Data.valid (A : Data) (S T : RatTriangle) :=
  decide (A.u < A.l ∧ A.U.count + 2 ≤ A.nu) &&
    check (upperQ S A.P A.u) A.U && lowerOK T A.E A.h A.c A.l A.L

theorem Data.sound {A : Data} {S T : RatTriangle} (ok : A.valid S T) :
    eigenvalue S.frame.triangle 2 < eigenvalue T.frame.triangle 3 := by
  simp only [Data.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hu,hk⟩,ha⟩,hb⟩ := ok
  exact lt_of_le_of_lt (second S A.P A.U hk ha)
    (lt_of_lt_of_le (by exact_mod_cast hu) (lower_checked T A.E hb))

def VerifiedCell (a b i j : ℕ) : Prop :=
  ∃ (hi : 0 < i*a) (hj : 0 < j*b) (A : Data), A.valid (corner i a hi) (corner j b hj)

theorem strict {a b i j} (H : VerifiedCell a b i j) : Prune.Strict a b i j := by
  obtain ⟨hi,hj,A,ok⟩ := H
  exact ⟨_,_,corner_apex i a hi,corner_apex j b hj,A.sound ok⟩

open Prune in
theorem main (H : Batch VerifiedCell) : MainStatement := by
  apply Prune.main
  intro r hr
  suffices ∀ n i w, Series VerifiedCell r.lo r.hi n i w → Series Strict r.lo r.hi n i w from
    this _ _ _ (H r hr)
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro i w h
    rw [Series] at h ⊢
    exact ⟨fun e => strict (h.1 e),ih _ _ h.2⟩

end TriangleSimplicity.Edge
