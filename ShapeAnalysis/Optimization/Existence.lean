import ShapeAnalysis.Optimization.Problem
import ShapeAnalysis.Optimization.RightMinimum
import Mathlib.Topology.Semicontinuity.Basic

/-! The direct method on one sublevel set and stability of numerical minimizers. -/
open Set
namespace ShapeAnalysis

variable {X : Type*} {S : Set X} {J : X → ℝ} {a : X}

/-- Coercivity is needed only up to one feasible comparison value. -/
theorem minimum_of_sublevel [TopologicalSpace X] (ha : a ∈ S)
    (hc : IsCompact {x ∈ S | J x ≤ J a}) (hl : LowerSemicontinuousOn J S) :
    ∃ x ∈ S, IsMinOn J S x := by
  obtain ⟨x,hx,hm⟩ := LowerSemicontinuousOn.exists_isMinOn (show {x ∈ S | J x ≤ J a}.Nonempty from ⟨a,ha,le_rfl⟩) hc
    (hl.mono (fun _ h => h.1))
  refine ⟨x,hx.1,isMinOn_iff.mpr fun y hy => ?_⟩
  rcases le_total (J y) (J a) with h|h
  · exact isMinOn_iff.mp hm y ⟨hy,h⟩
  · exact hx.2.trans h

/-- On compact families the equality case implies a positive deficit away
from every open neighborhood of the orbit. -/
theorem MinimizesUpTo.gap [TopologicalSpace X] {R : Setoid X}
    (hm : MinimizesUpTo S R J a) (hc : IsCompact S) (hl : LowerSemicontinuousOn J S)
    {U : Set X} (ho : IsOpen U) (hu : ∀ x ∈ S, R.r x a → x ∈ U) :
    ∃ δ > 0, ∀ x ∈ S, J x < J a + δ → x ∈ U := by
  by_cases h : (S \ U).Nonempty
  · obtain ⟨b,hb,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn h (hc.diff ho)
      (hl.mono sdiff_subset)
    have hp : J a < J b := (isMinOn_iff.mp hm.minimal b hb.1).lt_of_ne
      (fun he => hb.2 (hu b hb.1 ((hm.equality hb.1).mp he.symm)))
    refine ⟨J b - J a, sub_pos.mpr hp, fun x hx he => ?_⟩
    by_contra hn
    linarith [isMinOn_iff.mp hmin x ⟨hx,hn⟩]
  exact ⟨1,one_pos,fun x hx _ => by_contra fun hn => h ⟨x,hx,hn⟩⟩

/-- For a deficit controlling squared asymmetry, propagate uniform numerical
error and the optimization stopping tolerance separately. -/
theorem approximate_minimizer {A F : X → ℝ} {c ε δ : ℝ} (hc : 0 < c)
    (ha : a ∈ S) (stable : ∀ x ∈ S, c * A x ^ 2 ≤ J x - J a)
    (err : ∀ x ∈ S, |F x - J x| ≤ ε) {b : X} (hb : b ∈ S)
    (opt : ∀ x ∈ S, F b ≤ F x + δ) :
    |A b| ≤ Real.sqrt ((2*ε + δ) / c) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ hc]
  linarith [stable b hb, (abs_le.mp (err b hb)).1, (abs_le.mp (err a ha)).2, opt a ha]

namespace FEM.RightTriangles
open SpectralGeometry

/-- Extremal ratios in a bounded aspect range. All ranks retain multiplicity. -/
theorem ratio_extrema {K : Set Scales} (hc : IsCompact K) (hn : K.Nonempty)
    (i j : SpectralIndex) :
    let R := fun s => Triangle.eigenvalue (shape s) i / Triangle.eigenvalue (shape s) j
    (∃ s ∈ K, IsMinOn R K s) ∧ (∃ t ∈ K, IsMaxOn R K t) := by
  have h := (continuous_level i).div (continuous_level j)
    (fun s => (Triangle.eigenvalue_pos (shape s) j).ne')
  exact ⟨hc.exists_isMinOn hn h.continuousOn, hc.exists_isMaxOn hn h.continuousOn⟩

end FEM.RightTriangles
end ShapeAnalysis
