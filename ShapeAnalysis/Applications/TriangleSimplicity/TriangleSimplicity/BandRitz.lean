import TriangleSimplicity.BandFloor
import TriangleSimplicity.Rank
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Ritz
def coat (p : Poly) : Poly :=
  List.zipWith (fun x y => 4*x - 3*y) (p ++ [0]) (0::p)

def stiff (n : ℤ) (p q : Poly) : ℤ :=
  16*n^3*(100*moment (Ritz.deriv (coat p)) (Ritz.deriv (coat q)) 0 + 3186*moment p q 0)

def free (s : Spec) (n : ℤ) (p q : Poly) : ℤ :=
  let m := moment (coat p) (coat q) 0
  90000000*((s.b-1)*n*m-98700*(16*moment p q 0-m))

def cubic (s : Spec) (n : ℤ) (p : Patch) : Cubic :=
  let al := gram (stiff n) p.left
  let ar := gram (stiff n) p.right
  let jl := gram (free s n) p.left
  let jr := gram (free s n) p.right
  ⟨mix (64^3) (-(64^3)) (mix 1 1 jl jr) (mix 1 1 al ar),
   mix 4096 4096 (mix 1 (-1) jl jr) (mix 1 (-1) al ar),
   mix (-64) (-64) jl jr, mix (-1) 1 jl jr⟩

def endpoint (s : Spec) (n : ℤ) (p : Patch) : Bool :=
  let a := p.lo
  let b := p.hi
  let f := cubic s n p
  decide (a < b) && psd (polar f a a a) && psd (polar f a a b) &&
    psd (polar f a b b) && psd (polar f b b b)

def good (s : Spec) (p : Patch) : Bool :=
  joined p.left.f p.right.f && joined p.left.g p.right.g && independent p.left &&
    endpoint s s.lo p && endpoint s s.hi p

def spans (s : Spec) : Int → List Patch → Bool
  | a, [] => decide (a = 64)
  | a, p::ps => decide (p.lo = a) && good s p && spans s p.hi ps

variable {S : Spec} {n : ℤ}
theorem positive_cubic {p : Patch} (h : endpoint S n p = true)
    {t : ℝ} (hl : (p.lo:ℝ) ≤ t) (hu : t ≤ p.hi) (u v : ℝ) :
    0 ≤ atPoint (cubic S n p) t u v := by
  simp only [endpoint, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := h
  have hpos : 0 < (p.hi:ℝ) - p.lo := sub_pos.mpr (by exact_mod_cast hab)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 3*((p.hi:ℝ)-p.lo)^3 by positivity)
  rw [Ritz.bernstein]
  have a := sub_nonneg.mpr hl
  have b := sub_nonneg.mpr hu
  have := positive h₀ u v
  have := positive h₁ u v
  have := positive h₂ u v
  have := positive h₃ u v
  positivity

theorem find_patch {ps : List Patch} {a : ℤ} (hc : spans S a ps = true)
    {t : ℝ} (ha : (a:ℝ) ≤ t) (ht : t < 64) :
    ∃ p ∈ ps, good S p = true ∧ (p.lo:ℝ) ≤ t ∧ t ≤ p.hi := by
  induction ps generalizing a with
  | nil =>
    simp [spans] at hc
    subst a; norm_num at ha; linarith
  | cons p ps ih =>
    simp only [spans,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_total t (p.hi:ℝ) with h|h
    · exact ⟨p,List.mem_cons_self,hc.1.2,by rwa [hc.1.1],h⟩
    obtain ⟨r,hr,hr'⟩ := ih hc.2 h
    exact ⟨r,List.mem_cons_of_mem _ hr,hr'⟩

def cost (S : Spec) (n : ℤ) (p : Pair) (l u v : ℝ) :=
  form (gram (stiff n) p) u v / l - l * form (gram (free S n) p) u v

theorem expansion (S : Spec) (n : ℤ) (p : Patch) {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) (u v : ℝ) :
    atPoint (cubic S n p) (64*s) u v =
      -64^3*(1+s)*(1-s)*(cost S n p.left (1+s) u v + cost S n p.right (1-s) u v) := by
  simp only [atPoint,cubic,combine,cost]
  push_cast
  have hh : 0 < 1-s := by linarith
  field_simp
  ring


theorem negative {p : Patch} (h : endpoint S n p) {s : ℝ} (hs : 0 ≤ s) (ht : s < 1)
    (a : (p.lo:ℝ) ≤ 64*s) (b : 64*s ≤ p.hi) (u v : ℝ) :
    cost S n p.left (1+s) u v + cost S n p.right (1-s) u v ≤ 0 := by
  have H := positive_cubic h a b u v
  rw [expansion S n p hs ht] at H
  have hp' : 0 < 64^3*(1+s)*(1-s) := by have := sub_pos.mpr ht; positivity
  apply nonpos_of_mul_nonpos_right _ hp'
  linarith only [H]

end TriangleSimplicity.Band
