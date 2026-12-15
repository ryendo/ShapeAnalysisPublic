import ShapeAnalysis.Inverse.Inverse
import ShapeAnalysis.Applications.ReferenceTriangle.SineSpectrum
import Intval2Lean.Scalar

/-! Rational enclosures and noise separation for normalized spectral observations. -/
open Set Intval2Lean
namespace ShapeAnalysis.Triangle

structure RatioBox where
  second : Box
  third : Box

namespace RatioBox

def Holds (B : RatioBox) (z : ℝ × ℝ) : Prop :=
  B.second.Holds z.1 ∧ B.third.Holds z.2

abbrev QuotientOK (p q r : Box) := Box.MulOK p ⟨q.hi⁻¹,q.lo⁻¹⟩ r

/-- Independent checks of both divisions, with a common positive denominator. -/
theorem of_levels {T : Triangle} {p q r : Box} {B : RatioBox}
    (hp : p.Holds (T.eigenvalue 1)) (hq : q.Holds (T.eigenvalue 2))
    (hr : r.Holds (T.eigenvalue 3))
    (h : 0 < p.lo ∧ QuotientOK q p B.second ∧ QuotientOK r p B.third) :
    B.Holds T.ratios :=
  ⟨Box.divide hq hp ⟨Or.inl h.1,h.2.1⟩, Box.divide hr hp ⟨Or.inl h.1,h.2.2⟩⟩

def gap (a b : Box) : ℚ := max 0 (max (a.lo-b.hi) (b.lo-a.hi))

def separation (A B : RatioBox) : ℚ :=
  max (gap A.second B.second) (gap A.third B.third)

theorem gap_le {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (gap a b : ℝ) ≤ dist x y := by
  unfold gap
  push_cast
  rw [Real.dist_eq]
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · exact (sub_le_sub hx.1 hy.2).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (sub_le_sub hy.1 hx.2).trans (le_abs_self _)

theorem separation_le {A B : RatioBox} {x y : ℝ × ℝ}
    (hx : A.Holds x) (hy : B.Holds y) :
    (A.separation B : ℝ) ≤ dist x y := by
  rw [separation,Rat.cast_max,Prod.dist_eq]
  exact max_le_max (gap_le hx.1 hy.1) (gap_le hx.2 hy.2)

/-- Even uncertified measurements can be tested against a certified error
budget. A common measurement would violate the gap between the boxes. -/
theorem exclude {A B : RatioBox} {T U : Triangle} {δ ε : ℝ}
    (ht : A.Holds T.ratios) (hu : B.Holds U.ratios) (hg : δ + ε < (A.separation B : ℝ))
    {z : ℝ × ℝ} (hz : dist z T.ratios ≤ δ) : ε < dist z U.ratios := by
  have h := (separation_le ht hu).trans (dist_triangle _ z _)
  rw [dist_comm T.ratios z] at h
  linarith

/-- Separation of the true candidate from all noncongruent candidates
suffices, with no finiteness or global injectivity assumption. -/
theorem recover {S : Set Triangle} {T U : Triangle} (boxes : Triangle → RatioBox)
    (hs : ∀ V ∈ S, (boxes V).Holds V.ratios) (ht : T ∈ S) (hu : U ∈ S)
    {δ ε : ℝ} (hg : ∀ V ∈ S, ¬congruence.r T V →
      δ + ε < ((boxes T).separation (boxes V) : ℝ))
    {z : ℝ × ℝ} (hz : dist z T.ratios ≤ δ) (hf : dist z U.ratios ≤ ε) :
    congruence.r T U := by
  by_contra hn
  exact (exclude (hs T ht) (hs U hu) (hg U hu hn) hz).not_ge hf

/-- Exact data for the right isosceles reference triangle. -/
def reference : RatioBox := ⟨⟨2,2⟩,⟨13/5,13/5⟩⟩

open FEM.Reference in
theorem reference_holds : reference.Holds (ratios frame.triangle) := by
  rw [ratios,Sine.exact_first,Sine.exact_second,Sine.exact_third]
  have hp := Real.pi_pos
  have h₁ : 10 * Real.pi^2 / 9 / (5 * Real.pi^2 / 9) = 2 := by field_simp; ring
  have h₂ : 13 * Real.pi^2 / 9 / (5 * Real.pi^2 / 9) = 13/5 := by field_simp
  rw [h₁,h₂]
  norm_num [Holds,Box.Holds,reference]

end RatioBox
end ShapeAnalysis.Triangle
