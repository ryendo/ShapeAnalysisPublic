import ShapeAnalysis.Numerics.FEM.Refinement

/-! Unstructured triangular partitions for load projection. Independent local
depths may produce hanging nodes. No conformity of a nodal space is assumed. -/
open MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
noncomputable section
namespace ShapeAnalysis.FEM
variable {Ω : EuclideanDomain 2} {m : ℕ}

structure Triangulation (Ω : EuclideanDomain 2) (m : ℕ) where
  element : Fin m → Frame
  split : Ω.measure = Measure.sum fun i => (Triangle.domain (element i).triangle).measure

namespace Triangulation
variable (T : Triangulation Ω m) (depth : Fin m → ℕ)

def cells : Cells Ω m where
  cell i := Triangle.domain (T.element i).triangle
  convex _ := Triangle.region_convex _
  split := T.split

abbrev Children := Σ i, Fin (4 ^ depth i)
abbrev size := Fintype.card (Children depth)

def subframe (a : Children depth) := (T.element a.1).leaf (depth a.1) a.2

theorem count : size depth = ∑ i, 4 ^ depth i := by
  simp [size,Children,Fintype.card_sigma]

def refine : Triangulation Ω (size depth) where
  element i := T.subframe depth ((Fintype.equivFin _).symm i)
  split := by
    let μ := fun a : Children depth => (Triangle.domain (T.subframe depth a).triangle).measure
    rw [T.split]
    refine Eq.trans ?_ (Measure.sum_comp_equiv (Fintype.equivFin _).symm μ).symm
    rw [Measure.sum_fintype,Measure.sum_fintype,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => ((T.element i).leaf_measure (depth i)).trans
      (Measure.sum_fintype _)

/-- Each local refinement depth can be chosen from a different diameter. -/
theorem width {h : ℝ} (hd : ∀ a i j,
    ‖(T.element a).vertex i - (T.element a).vertex j‖ ≤ h * 2^(depth a)) :
    (T.refine depth).cells.Width h := by
  intro k x hx y hy
  let a := (Fintype.equivFin (Children depth)).symm k
  refine (T.subframe depth a).edge_bound (fun i j => ?_) hx hy
  rw [subframe,Frame.leaf_length,div_le_iff₀ (by positivity)]
  exact hd a.1 i j

theorem adaptive_data {h : ℝ} (hd : ∀ a i j,
    ‖(T.element a).vertex i - (T.element a).vertex j‖ ≤ h * 2^(depth a))
    (w : zeroGraph Ω) :
    ∃ z, ‖valueZero Ω w - (T.refine depth).cells.load z‖^2 ≤ h^2 * ‖gradZero Ω w‖^2 :=
  (T.refine depth).cells.approximation (T.width depth hd) w

end Triangulation
end ShapeAnalysis.FEM
