import ShapeAnalysis.Certificates.Intval2Lean
import ShapeAnalysis.Spectrum.Triangles

/-! Executable binary branch and bound with a proof that no feasible point
is discarded. Unresolved boxes survive, including ties on the boundary. -/
open Intval2Lean SpectralGeometry
namespace ShapeAnalysis.Subdivision

variable {X C : Type*}

/-- Both children must cover the parent's feasible set. -/
structure Split (X C : Type*) where
  contains : C → X → Prop
  children : C → C × C
  cover : ∀ c x, contains c x → contains (children c).1 x ∨ contains (children c).2 x

namespace Split
variable (S : Split X C) (keep : C → Bool)

def search : ℕ → C → List C
  | 0, c => if keep c then [c] else []
  | n+1, c => if keep c then search n (S.children c).1 ++ search n (S.children c).2 else []

theorem complete {x : X} (ok : ∀ c, S.contains c x → keep c = true)
    (n : ℕ) (c : C) (h : S.contains c x) :
    ∃ d ∈ S.search keep n c, S.contains d x ∧ keep d = true := by
  induction n generalizing c with
  | zero => exact ⟨c,by simp [search,ok c h],h,ok c h⟩
  | succ n ih =>
    rw [search,if_pos (ok c h)]
    rcases S.cover c x h with h'|h'
    · obtain ⟨d,hd,he⟩ := ih _ h'
      exact ⟨d,List.mem_append_left _ hd,he⟩
    · obtain ⟨d,hd,he⟩ := ih _ h'
      exact ⟨d,List.mem_append_right _ hd,he⟩

theorem minimum {J : X → ℝ} (bound : C → ℚ) (valid : ∀ c x, S.contains c x → bound c ≤ J x)
    (n : ℕ) (c : C) (u : ℚ)
    (done : S.search (fun d => decide (bound d ≤ u)) n c = []) :
    ∀ x, S.contains c x → (u : ℝ) < J x := by
  intro x hx
  by_contra! hn
  obtain ⟨d,hd,_⟩ := S.complete (fun d => decide (bound d ≤ u))
    (x := x) (fun s hs => decide_eq_true (by exact_mod_cast (valid s x hs).trans hn)) n c hx
  simp [done] at hd

end Split

def halves : Split ℝ Box where
  contains := Box.Holds
  children b := (⟨b.lo,(b.lo+b.hi)/2⟩, ⟨(b.lo+b.hi)/2,b.hi⟩)
  cover b x hx := by
    rcases le_total x (((b.lo+b.hi)/2 : ℚ) : ℝ) with h|h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩

def overlap (a b : Box) : Bool := decide (a.lo ≤ b.hi ∧ b.lo ≤ a.hi)

theorem overlap_of_common {a b : Box} {x : ℝ} (ha : a.Holds x) (hb : b.Holds x) :
    overlap a b = true :=
  decide_eq_true ⟨by exact_mod_cast ha.1.trans hb.2,by exact_mod_cast hb.1.trans ha.2⟩

/-- Search for the physical scale from one noisy spectral observation.
The interval for the reference eigenvalue may come from any certificate. -/
def possible (reference data s : Box) : Bool :=
  if 0 < s.lo then overlap ⟨reference.lo/s.hi^2, reference.hi/s.lo^2⟩ data else true

def reconstruct (n : ℕ) (reference data s : Box) :=
  halves.search (possible reference data) n s

theorem scale_complete (T : Triangle) (k : SpectralIndex) {x : ℝ} (hx : 0 < x)
    {reference data s : Box} (hr : reference.Holds (T.eigenvalue k))
    (hd : data.Holds ((T.scale x hx).eigenvalue k)) (hs : s.Holds x) (n : ℕ) :
    ∃ b ∈ reconstruct n reference data s, b.Holds x ∧ possible reference data b = true := by
  rw [Triangle.eigenvalue_scale] at hd
  apply halves.complete _ _ _ _ hs
  intro b hb
  change b.Holds x at hb
  unfold possible
  split
  · rename_i h
    apply overlap_of_common _ hd
    have hl : (0:ℝ) < b.lo := by exact_mod_cast h
    have hu := hx.trans_le hb.2
    simp only [Box.Holds, Rat.cast_div, Rat.cast_pow]
    constructor
    · exact (div_le_div_of_nonneg_right hr.1 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (T.eigenvalue_pos k).le (by positivity)
          (pow_le_pow_left₀ hx.le hb.2 2))
    · exact (div_le_div_of_nonneg_left (T.eigenvalue_pos k).le (by positivity)
        (pow_le_pow_left₀ hl.le hb.1 2)).trans (div_le_div_of_nonneg_right hr.2 (sq_nonneg _))
  · rfl

end ShapeAnalysis.Subdivision
