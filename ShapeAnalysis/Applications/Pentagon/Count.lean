import ShapeAnalysis.Applications.Pentagon.Fields

/-! From three polynomial Gram tables to strict enclosures. -/
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open ShapeAnalysis.FEM.Reference.Poly ShapeAnalysis.Verified
namespace ShapeAnalysis.Pentagon

structure Entry where
  mass : ℤ
  energy : ℤ
  flux : ℤ

def Entry.shift (e : Entry) (a b : ℚ) : ℚ :=
  e.energy - (a+b)*16*e.mass + a*b*16*e.flux

structure Family where
  d : ℕ
  rule : Rule
  trials : Fin 2 → Trial
  table : Fin 2 → Fin 2 → Entry

namespace Family
variable (F : Family)

structure Valid : Prop where
  rule : F.rule.Valid F.d
  trial : ∀ i, (F.trials i).Valid
  degree : ∀ i, let t := F.trials i
                fits F.d t.f ∧ fits F.d t.g ∧ fits F.d t.h ∧ fits F.d t.k
  pair : ∀ i j, i ≤ j →
    let t := F.trials i
    let u := F.trials j
    let e := F.table i j
    sumPair F.rule t.f u.f = e.mass ∧ sumPair F.rule t.g u.f = e.energy ∧
    sumPair F.rule t.h u.h + sumPair F.rule t.k u.k = e.flux

def Factors (a b : ℚ) (C : LDL 2) : Prop :=
  ∀ i j, i ≤ j → (F.table i j).shift a b = C.entry i j

local notation "M" => valueZero Ω
local notation "D" => gradZero Ω
variable {F}

theorem count (h : F.Valid) {a b : ℚ} (ha : 0 ≤ a) (hab : a < b)
    {C : LDL 2} (hc : F.Factors a b C) :
    (SpecGeo.compactProblem Ω).countLE a + C.count ≤
      (SpecGeo.compactProblem Ω).countLT b := by
  choose x hx hg using fun i => (F.trials i).realize (h.trial i)
  let s := fun i => (F.trials i).flux
  let H := (F.rule.factor : ℝ)
  have hp : 0 < H := Nat.cast_pos.mpr h.rule.pos
  apply flux_count x s (fun i => (F.trials i).weak (h.trial i) _ (hx i))
    (by exact_mod_cast ha) (by exact_mod_cast hab) (show 0 < (16*H)⁻¹ by positivity) C
  have entry (i j : Fin 2) (ij : i ≤ j) :
      inner ℝ (D (x i)) (D (x j)) - (a+b:ℝ)*inner ℝ (M (x i)) (M (x j)) +
        (a:ℝ)*b*inner ℝ (s i) (s j) = (16*H)⁻¹ * (C.entry i j : ℝ) := by
    obtain ⟨fi,gi,hi,ki⟩ := h.degree i
    obtain ⟨fj,_,hj,kj⟩ := h.degree j
    obtain ⟨m,e,r⟩ := h.pair i j ij
    have em : ((F.table i j).mass : ℝ) = H * inner ℝ (M (x i)) (M (x j)) := by
      rw [← m,gram_eq h.rule fi fj,L2.inner_def]
      apply congrArg (H * ·)
      apply integral_congr_ae
      filter_upwards [hx i,hx j] with z h₁ h₂
      rw [Real.inner_apply,h₁,h₂]
    have ee : ((F.table i j).energy : ℝ) = H * (16 * inner ℝ (D (x i)) (D (x j))) := by
      rw [← e,gram_eq h.rule gi fj,hg]
      apply congrArg (H * ·)
      apply integral_congr_ae
      filter_upwards [hx j] with z hz
      rw [hz]
    have es : ((F.table i j).flux : ℝ) = H * inner ℝ (s i) (s j) := by
      dsimp [s]
      rw [← r,Int.cast_add,gram_eq h.rule hi hj,gram_eq h.rule ki kj,Trial.inner_flux,mul_add]
    rw [← hc i j ij, Entry.shift]
    push_cast
    rw [em,ee,es]
    field_simp
  intro i j
  rcases le_total i j with hij|hji
  · exact entry i j hij
  have hs : C.entry i j = C.entry j i := by
    rw [LDL.entry,LDL.entry,Finset.inter_comm]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs,real_inner_comm,real_inner_comm (M (x j)) (M (x i)),real_inner_comm (s j) (s i)]
  exact entry j i hji

theorem enclose (h : F.Valid) (k : SpectralIndex) (l u b : ℚ) (L U : LDL 2)
    (hb : (b:ℝ) ≤ eigenvalue 3) (hl : F.Factors l b L) (hu : F.Factors 0 u U)
    (hi : 0 ≤ l ∧ l < b ∧ 0 < u ∧ 2 < k.val + L.count ∧ k.val ≤ 0 + U.count) :
    eigenvalue k ∈ Ioo (l:ℝ) (u:ℝ) :=
  SpecGeo.ranked_of_counts Ω k (p := 0) (m := 2) (fun h => absurd h (by decide))
    hb (count h hi.1 hi.2.1 hl) (count h le_rfl hi.2.2.1 hu) hi.2.2.2.1 hi.2.2.2.2

end Family
end ShapeAnalysis.Pentagon
