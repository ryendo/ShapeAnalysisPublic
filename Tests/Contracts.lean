import ShapeAnalysis
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace ShapeAnalysis.Tests

/-- One region uses a direct comparison and the other uses a uniform bound.
The domain is the entire closed half line. -/
example : MinimizesUpTo (Set.Ici (0 : ℝ)) (Setoid.ker id) id 0 := by
  let cell : Bool → Set ℝ := fun b => if b then Set.Ici 1 else Set.Iic 1
  have cover : Covers (Set.Ici (0 : ℝ)) cell := by
    intro x _
    rcases le_total x 1 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine minimizesUpTo_of_cover (Set.self_mem_Ici) (by intro x y _ _ he; exact he)
    (show id (0 : ℝ) ≤ 0 from le_rfl) cover ?_
  intro i
  cases i
  · exact Or.inl (fun x hx hn => lt_of_le_of_ne hx.1 (Ne.symm hn))
  · exact Or.inr ⟨1, zero_lt_one, fun _ hx => hx.2⟩

/-- A constant observation cannot distinguish two inequivalent parameters. This test catches
a definition of identifiability that checks only separated parameter pairs. -/
example : ¬IdentifiesOn Set.univ (Setoid.ker (id : Bool → Bool)) (fun _ => (0 : ℝ)) := by
  intro h
  have he : false = true := h (Set.mem_univ false) (Set.mem_univ true) rfl
  contradiction

/-- Disjoint cells are distinguished by a coordinate. Equal-cell pairs still
need a local argument. -/
example : IdentifiesOn Set.univ (Setoid.ker (id : Bool → Bool))
    (fun b => if b then (3 : ℝ) else 1) := by
  let cell : Bool → Set Bool := fun i => {i}
  have cover : Covers Set.univ cell := fun x _ => ⟨x, rfl⟩
  apply identifiesOn_of_cover cover
  intro i j
  by_cases he : i = j
  · left
    rintro x ⟨_, hx⟩ y ⟨_, hy⟩ _
    exact (show x = i from hx).trans (he.trans (show y = j from hy).symm)
  · right
    let g : Bool → ℝ := fun b => if b then 3 else 1
    have enc (b : Bool) : EnclosesOn (Set.univ ∩ cell b) (id ∘ g) (g b) (g b) := by
      intro x hx
      have hb : x = b := hx.2
      subst x
      exact ⟨le_rfl, le_rfl⟩
    refine ⟨id, g i, g i, g j, g j, enc i, enc j, ?_⟩
    cases i <;> cases j <;> first | exact (he rfl).elim | norm_num [g]
end ShapeAnalysis.Tests

#print axioms ShapeAnalysis.ClassifiesOn.eq_iff
#print axioms ShapeAnalysis.minimizesUpTo_of_cover
#print axioms ShapeAnalysis.identifiesOn_of_cover
#print axioms ShapeAnalysis.Triangle.unitArea_representative
#print axioms ShapeAnalysis.Triangle.area_scale
#print axioms ShapeAnalysis.eigenbranch_hasDerivAt
#print axioms ShapeAnalysis.form_error

namespace ShapeAnalysis.Tests
open Set

private theorem square_fderiv (x : ℝ) :
    HasFDerivAt (fun t : ℝ => t ^ 2) ((2*x) • ContinuousLinearMap.id ℝ ℝ) x := by
  have ht : ContinuousLinearMap.toSpanSingleton ℝ (2*x) = (2*x) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  rw [← ht]
  have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using! ((hasDerivAt_id' x).pow 2)
  exact hd.hasFDerivAt

/-- The derivative need only be controlled on the admissible cell. -/
example : IdentifiesOn (Icc (1 : ℝ) 2) (Setoid.ker id) (fun t : ℝ => t ^ 2) := by
  let I := ContinuousLinearMap.id ℝ ℝ
  refine identifiesOn_of_derivative (D := fun t => (2 * t) • I)
    (convex_Icc _ _) ((1 / 3 : ℝ) • I) ?_ (q := 1/3) (by norm_num) ?_
  · intro x _
    exact (square_fderiv x).hasFDerivWithinAt
  · intro x hx
    have he : ((1/3 : ℝ) • I).comp ((2*x) • I) - I = (2*x/3 - 1) • I := by
      ext
      simp [I]
      ring
    rw [he, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one, abs_le]
    constructor <;> linarith [hx.1, hx.2]

example : MinimizesUpTo univ (Setoid.ker id) (fun t : ℝ => t ^ 2) 0 := by
  refine minimize_of_radial (G := fun x => (2*x) • ContinuousLinearMap.id ℝ ℝ)
    (mem_univ _) (convex_univ.starConvex (mem_univ _)) ?_ ?_
  · intro x _
    exact (square_fderiv x).hasFDerivWithinAt
  · intro x _ hx
    simp
    nlinarith [sq_pos_of_ne_zero hx]

end ShapeAnalysis.Tests

#print axioms ShapeAnalysis.identifiesOn_of_derivative
#print axioms ShapeAnalysis.minimize_of_radial

namespace ShapeAnalysis.SineCount

example : count 0 = 0 ∧ count 4 = 0 ∧ count 5 = 1 := by decide +kernel

example : radiusSq 19 = 65 ∧ radiusSq 20 = 65 := by
  rw [radiusSq_eq_iff (by decide : 0 < 19),radiusSq_eq_iff (by decide : 0 < 20)]
  decide +kernel

example : count 2721 = 1024 ∧ count 2722 = 1025 := by decide +kernel

end ShapeAnalysis.SineCount
#print axioms ShapeAnalysis.SineCount.radiusSq_eq_iff

namespace ShapeAnalysis.FEM.Lattice

example : labels 0 = [] ∧ labels 1 = [] := by decide +kernel
example : dofs 2 = 3 ∧ dofs 3 = 21 ∧ dofs 4 = 105 := by decide +kernel

/-- A clockwise input and two neighboring vertices on the 64-element grid. -/
private def sample : RatTriangle where
  x := ![0,3,0]
  y := ![3,0,0]
  valid := by decide +kernel

example : RatTriangle.mass (show Numbering 3 21 from enumerate 3) 0 1 = 1/384 := by decide +kernel
example : sample.stiffness (show Numbering 3 21 from enumerate 3) 0 1 = -2/9 := by decide +kernel

end ShapeAnalysis.FEM.Lattice
