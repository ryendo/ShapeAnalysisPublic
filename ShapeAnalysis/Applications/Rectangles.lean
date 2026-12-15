import ShapeAnalysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two questions on the same parameter space of rectangle side lengths.
Rigid motions are factored out by design. The remaining symmetry exchanges sides. -/
namespace ShapeAnalysis.Rectangles
noncomputable section

abbrev Sides := ℝ × ℝ

def positive : Set Sides := {p | 0 < p.1 ∧ 0 < p.2}
def area (p : Sides) := p.1 * p.2
def perimeter (p : Sides) := 2 * (p.1 + p.2)
def data (p : Sides) := (area p, perimeter p)
def unitArea : Set Sides := {p | p ∈ positive ∧ area p = 1}

def unordered : Setoid Sides where
  r p q := p = q ∨ p = q.swap
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Prod.swap_swap _).symm
    · intro x y z h g
      rcases h with rfl | rfl <;> rcases g with rfl | rfl <;>
        simp [Prod.swap_swap]

theorem invariant (S : Set Sides) : InvariantOn S unordered data := by
  intro x y _ _ he
  rcases he with rfl | rfl
  · rfl
  · simp [data, area, perimeter, mul_comm, add_comm]

/-- Area and perimeter recover the unordered pair of positive side lengths. -/
theorem recover : ClassifiesOn positive unordered data := by
  refine ⟨invariant _, ?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ _ _ h
  change (a*b, 2*(a+b)) = (c*d, 2*(c+d)) at h
  obtain ⟨hp, hs⟩ := Prod.mk.inj h
  have he : a + b = c + d := by linarith
  have hz : (a-c)*(a-d) = 0 := by nlinarith [congrArg (a * ·) he]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (Prod.ext (sub_eq_zero.mp h) (show b = d by linarith))
  · exact Or.inr (Prod.ext (sub_eq_zero.mp h) (show b = c by linarith))

/-- The square minimizes perimeter among unit-area rectangles with the exact equality case. -/
theorem square : MinimizesUpTo unitArea unordered perimeter (1,1) := by
  refine minimizesUpTo_of_strict ⟨⟨one_pos, one_pos⟩, mul_one 1⟩ ?_ ?_
  · intro x y hx hy he
    exact congrArg Prod.snd (invariant unitArea hx hy he)
  · rintro ⟨a,b⟩ ⟨⟨ha,_⟩, hab⟩ hn
    change a*b = 1 at hab
    change 0 < a at ha
    have hne : a ≠ 1 := by
      intro h
      subst a
      exact hn (Or.inl (Prod.ext rfl (show b = 1 by simpa using hab)))
    have h : 0 < a * (a + b - 2) := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    change 2 * ((1:ℝ) + 1) < 2 * (a+b)
    linarith [pos_of_mul_pos_right h ha.le]

end
end ShapeAnalysis.Rectangles

#print axioms ShapeAnalysis.Rectangles.recover
#print axioms ShapeAnalysis.Rectangles.square
