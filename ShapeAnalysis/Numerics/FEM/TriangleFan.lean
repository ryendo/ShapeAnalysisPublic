import ShapeAnalysis.Numerics.FEM.FanBounds

/-! Automatic centroid coordinates for a given nondegenerate triangle. -/
noncomputable section
open Set
namespace ShapeAnalysis.Triangle
variable (T : Triangle)

def barycentric : AffineBasis (Fin 3) ℝ Plane :=
  ⟨T.points, T.independent, interior_convexHull_nonempty_iff_affineSpan_eq_top.mp
    (region_nonempty T)⟩

def barycenter := Finset.univ.centroid ℝ (barycentric T)

/-- Move the barycentre to zero, preserving all Dirichlet levels. -/
def fan : FEM.Frame where
  vertex i := -barycenter T + T.points i
  weight i := ((barycentric T).coord i).comp
    (AffineEquiv.constVAdd ℝ Plane (barycenter T)).toAffineMap
  node i j := by
    change (barycentric T).coord i (barycenter T + (-barycenter T + barycentric T j)) = _
    rw [add_neg_cancel_left, AffineBasis.coord_apply]
  total x := (barycentric T).sum_coord_apply_eq_one (barycenter T + x)
  reconstruct x := by
    let y := barycenter T + x
    have hy := (barycentric T).affineCombination_coord_eq_self y
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((barycentric T).sum_coord_apply_eq_one y)] at hy
    change ∑ i, (barycentric T).coord i y • (-barycenter T + barycentric T i) = x
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      (barycentric T).sum_coord_apply_eq_one y, one_smul, hy]
    exact neg_add_cancel_left _ _

theorem fan_center (i) : (fan T).weight i 0 = 1/3 := by
  change (barycentric T).coord i (barycenter T + 0) = _
  rw [add_zero, barycenter, AffineBasis.coord_apply_centroid _ (Finset.mem_univ i)]
  norm_num

theorem fan_congruent : congruence.r T (fan T).triangle := by
  let e := AffineIsometryEquiv.constVAdd ℝ Plane (-barycenter T)
  exact ⟨e, (region_transform T e.toContinuousAffineEquiv).symm⟩

/-- A computable Rayleigh upper bound from the three barycentric gradients. -/
theorem centroid_upper :
    eigenvalue T 1 ≤ 2 * ∑ i, ‖(fan T).slope i‖^2 := by
  have he := eigenvalue_invariant 1 (mem_univ _) (mem_univ _) (fan_congruent T)
  change eigenvalue T 1 = eigenvalue (fan T).triangle 1 at he
  rw [he]
  refine ((fan T).upper (fan_center T)).trans ?_
  unfold FEM.Frame.quotient FEM.Frame.density
  exact le_of_eq (by ring)

end ShapeAnalysis.Triangle
