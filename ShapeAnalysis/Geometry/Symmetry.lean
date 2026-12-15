import Mathlib.Order.Filter.Extr

/-! Shape constraints, symmetries and exact problem statements. -/
namespace ShapeAnalysis

variable {X Y : Type*}

/-- The output is independent of the representative among admissible shapes. -/
def InvariantOn (S : Set X) (R : Setoid X) (F : X → Y) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → R.r x y → F x = F y

end ShapeAnalysis
