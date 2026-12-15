import ShapeAnalysis.Geometry.Symmetry

namespace ShapeAnalysis
variable {X Y : Type*}

/-- Feasibility, global minimality and the full equality case. Use the order
dual of the objective space for maximization. -/
structure MinimizesUpTo [Preorder Y] (S : Set X) (R : Setoid X) (J : X → Y) (a : X) : Prop where
  feasible : a ∈ S
  minimal : IsMinOn J S a
  equality : ∀ ⦃x⦄, x ∈ S → (J x = J a ↔ R.r x a)

theorem minimizesUpTo_of_strict [LinearOrder Y] {S : Set X} {R : Setoid X}
    {J : X → Y} {a : X} (ha : a ∈ S) (hinv : InvariantOn S R J)
    (h : ∀ x ∈ S, ¬R.r x a → J a < J x) : MinimizesUpTo S R J a := by
  refine ⟨ha, isMinOn_iff.mpr ?_, ?_⟩
  · intro x hx
    by_cases he : R.r x a
    · exact (hinv hx ha he).symm.le
    · exact (h x hx he).le
  · intro x hx
    refine ⟨fun e => ?_, hinv hx ha⟩
    by_contra hn
    exact (h x hx hn).ne e.symm

end ShapeAnalysis
