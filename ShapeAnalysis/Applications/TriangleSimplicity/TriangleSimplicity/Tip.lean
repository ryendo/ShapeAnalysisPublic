import TriangleSimplicity.Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Angular coverage of the punctured equilateral neighbourhood. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle Real
namespace TriangleSimplicity.Tip
open Grid

def angle (x y : ℝ) := Real.arctan ((x-1/2)/(Real.sqrt 3/2-y))

theorem angle_range {T x y} (p : Chart T x y) :
    0 ≤ angle x y ∧ angle x y ≤ π/3 := by
  have ha := p.half
  have hd := p.disk
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : y < Real.sqrt 3/2 := by
    by_contra! h'
    have hn := Real.sqrt_nonneg 3
    have hh := pow_le_pow_left₀ (by positivity) h' 2
    rcases p.puncture with ne|ne
    · nlinarith [lt_of_le_of_ne ha (Ne.symm ne)]
    · apply ne; nlinarith [sq_nonneg (x-1/2)]
  have hm : (x-1/2)/(Real.sqrt 3/2-y) ≤ Real.sqrt 3 := by
    rw [div_le_iff₀ (sub_pos.mpr h)]
    linarith [sq_nonneg (x-1/2),sq_nonneg (y-Real.sqrt 3/2)]
  refine ⟨Real.arctan_nonneg.mpr (div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr h).le), ?_⟩
  have he : arctan (Real.sqrt 3) = π/3 := by
    rw [← tan_pi_div_three, Real.arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  exact (Real.arctan_mono hm).trans he.le

def entry (i : ℕ) :=
  (sectors[i/25]?.getD 0) / (B*B)^(i%25)

private theorem slot {n w : ℕ} (h : bins n w = true) (k : ℕ) (hk : k < n) :
    upper (w/(B*B)^k) + 36000000 ≤ lower (w/(B*B)^k) := by
  induction n generalizing w k with
  | zero => omega
  | succ n ih =>
    simp only [bins, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih h.2 k (by omega)

theorem spread {i : ℕ} (hi : i < 1000) :
    bound (upper (entry i)) + 36 ≤ bound (lower (entry i)) := by
  have h : i/25 < sectors.length := by have := sectorCount; omega
  have b := List.all_eq_true.mp checkedBins _ (List.getElem_mem h)
  have h' : upper (entry i) + 36000000 ≤ lower (entry i) := by
    simp only [entry,List.getElem?_eq_getElem h,Option.getD_some]
    exact slot b _ (Nat.mod_lt _ (by decide))
  have h'' : (upper (entry i):ℝ) + 36000000 ≤ (lower (entry i):ℝ) := by exact_mod_cast h'
  unfold bound E; linarith

def Sector (i : ℕ) (x y : ℝ) :=
  (i:ℝ) * π/3000 ≤ angle x y ∧ angle x y ≤ ((i:ℝ)+1) * π/3000

theorem locate {T x y} (p : Chart T x y) : ∃ i < 1000, Sector i x y := by
  obtain ⟨ha,hb⟩ := angle_range p
  let z := 3000 * angle x y / π
  have hz : 0 ≤ z := by unfold z; positivity
  have ht : z ≤ 1000 := by unfold z; rw [div_le_iff₀ pi_pos]; linarith
  let i := min ⌊z⌋₊ 999
  have H : (i:ℝ) ≤ z := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hz)
  have K : z ≤ (i:ℝ) + 1 := by
    unfold i; rw [Nat.cast_min]
    rcases le_total (⌊z⌋₊ : ℝ) (↑(999:ℕ) : ℝ) with h|h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one z).le
    · rw [min_eq_right h]; norm_num; exact ht
  unfold z at H K
  rw [le_div_iff₀ pi_pos] at H
  rw [div_le_iff₀ pi_pos] at K
  exact ⟨i,by unfold i; omega, by unfold Sector; constructor <;> linarith⟩

/-- The common shift cancels. This implication needs no separate exact
spectral identity at the centre. -/
def QuotientInputs : Prop :=
  ∀ (T : Triangle) (x y : ℝ), Chart T x y →
    0 < radiusSq x y → radiusSq x y ≤ (4/100000)^2 →
    ∀ i < 1000, Sector i x y →
      (eigenvalue T 2 - 112*π^2/9) / √(radiusSq x y) ≤ bound (upper (entry i)) ∧
      bound (lower (entry i)) ≤ (eigenvalue T 3 - 112*π^2/9) / √(radiusSq x y)

theorem split (H : QuotientInputs) {T x y} (p : Chart T x y)
    (hr : 0 < radiusSq x y) (hs : radiusSq x y ≤ (4/100000)^2) :
    eigenvalue T 2 + 36 * √(radiusSq x y) ≤ eigenvalue T 3 := by
  obtain ⟨i,hi,hw⟩ := locate p
  obtain ⟨hu,hl⟩ := H T x y p hr hs i hi hw
  have hp := Real.sqrt_pos.mpr hr
  rw [div_le_iff₀ hp] at hu
  rw [le_div_iff₀ hp] at hl
  linarith only [hu,hl,mul_le_mul_of_nonneg_right (spread hi) hp.le]

/-- Entries of (S⁻¹ S⁻ᵀ - I)/t applied as a quadratic form. The affine
columns are (1,0) and (ta/h,(h+tb)/h). -/
theorem pullback (h a b t u v : ℝ) (ht : t ≠ 0) (hy : h+t*b ≠ 0) :
    (u^2 + ((h*v-t*a*u)/(h+t*b))^2 - (u^2+v^2))/t =
    (t*a^2*u^2 - 2*a*h*u*v - b*(2*h+t*b)*v^2)/(h+t*b)^2 := by
  field_simp
  ring

end TriangleSimplicity.Tip
