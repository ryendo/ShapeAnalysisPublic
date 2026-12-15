import ShapeAnalysis.Geometry.Symmetry

namespace ShapeAnalysis
variable {X Y : Type*}

/-- The inverse implication alone. For instance it may hold for data with a
chosen coordinate frame, even when the data are not invariant. -/
def IdentifiesOn (S : Set X) (R : Setoid X) (F : X → Y) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → F x = F y → R.r x y

/-- Classification of admissible shapes up to the specified equivalence. -/
def ClassifiesOn (S : Set X) (R : Setoid X) (F : X → Y) : Prop :=
  InvariantOn S R F ∧ IdentifiesOn S R F

theorem ClassifiesOn.eq_iff {S : Set X} {R : Setoid X} {F : X → Y}
    (h : ClassifiesOn S R F) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    F x = F y ↔ R.r x y :=
  ⟨h.2 hx hy, h.1 hx hy⟩

end ShapeAnalysis
