import ShapeAnalysis.Numerics.FEM.Moments
import ShapeAnalysis.Spectrum.Triangles
import ShapeAnalysis.Numerics.FEM.Mesh

/-! Exact assembly for the one interior degree of freedom in a centroid fan. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame) (center : ∀ i, F.weight i 0 = 1/3)

def slope (i : Fin 3) : Plane →L[ℝ] ℝ :=
  (3:ℝ) • (F.weight i).linear.toContinuousLinearMap

def branch (i : Fin 3) (x : Plane) := 1 + F.slope i x

include center in
theorem branch_eq (i : Fin 3) (x : Plane) : F.branch i x = 3 * F.weight i x := by
  have h := congrFun (AffineMap.decomp (F.weight i)) x
  change F.weight i x = (F.weight i).linear x + F.weight i 0 at h
  rw [center] at h
  change 1 + 3 * (F.weight i).linear x = _
  linarith

def height (x : Plane) := min (F.branch 0 x) (min (F.branch 1 x) (F.branch 2 x))

def chosen : Plane → Plane →L[ℝ] ℝ :=
  chooseSlope (F.branch 0) (fun x => min (F.branch 1 x) (F.branch 2 x))
    (fun _ => F.slope 0) (chooseSlope (F.branch 1) (F.branch 2) (fun _ => F.slope 1)
      (fun _ => F.slope 2))

theorem active (x : Plane) :
    ∃ i, F.chosen x = F.slope i ∧ F.height x = F.branch i x := by
  unfold height chosen chooseSlope
  split
  · next h => exact ⟨0,rfl,min_eq_left h⟩
  · next h =>
    rw [min_eq_right (le_of_not_ge h)]
    split
    · next h1 => exact ⟨1,rfl,min_eq_left h1⟩
    · next h1 => exact ⟨2,rfl,min_eq_right (le_of_not_ge h1)⟩

theorem height_le (i : Fin 3) (x : Plane) : F.height x ≤ F.branch i x := by
  fin_cases i <;> simp [height]

include center in
theorem height_on_element {i : Fin 3} {x : Plane} (hx : x ∈ (F.element center i).hull) :
    F.height x = 3 * F.weight i x := by
  obtain ⟨j, _, hj⟩ := F.active x
  rw [← F.branch_eq center]
  refine (F.height_le i x).antisymm ?_
  rw [hj, F.branch_eq center, F.branch_eq center]
  exact mul_le_mul_of_nonneg_left (((F.mem_element center i x).mp hx).2 j) (by norm_num)

include center in
theorem height_le_one (x : Plane) : F.height x ≤ 1 := by
  have h := F.total x
  rw [Fin.sum_univ_three] at h
  have hu (i) := (F.height_le i x).trans (F.branch_eq center i x).le
  linarith [hu 0, hu 1, hu 2]

def tent (center : ∀ i, F.weight i 0 = 1/3) : Tent (Triangle.domain F.triangle) where
  height := F.height
  slope := F.chosen
  approx := (affine 1 (F.slope 0)).minimum ((affine 1 (F.slope 1)).minimum (affine 1 (F.slope 2)))
  cont := by unfold height branch; fun_prop
  inside x := by
    change x ∈ Triangle.region F.triangle ↔ 0 < F.height x
    rw [F.mem_region, height, lt_min_iff, lt_min_iff]
    simp only [F.branch_eq center, Fin.forall_fin_succ]
    norm_num
  upper := F.height_le_one center

theorem euler (x : Plane) : F.chosen x x = F.height x - 1 := by
  obtain ⟨i,he,hi⟩ := F.active x
  rw [he, hi, branch]
  ring

def density := (∑ i, ‖F.slope i‖^2) / 3

def moment : Plane := (1/3:ℝ) • ∑ i, ‖F.slope i‖^2 • F.vertex i

include center in
theorem slope_vertex (i j : Fin 3) :
    F.slope i (F.vertex j) = (if i = j then 3 else 0) - 1 := by
  have h := F.branch_eq center i (F.vertex j)
  rw [F.node, branch] at h
  split_ifs at h ⊢ <;> linarith

include center in
theorem slope_sq (x : Plane) :
    ‖F.chosen x‖^2 = F.density + F.chosen x F.moment := by
  obtain ⟨i,hi,_⟩ := F.active x
  rw [hi, density, moment, map_smul, map_sum]
  simp only [map_smul, F.slope_vertex center, smul_eq_mul, mul_sub, mul_ite,
    mul_zero, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

def quotient := 6 * F.density

theorem volume_domain :
    (Triangle.domain F.triangle).measure.real univ = Triangle.area F.triangle := by
  simp [EuclideanDomain.measure, measureReal_def, Triangle.area, Triangle.domain]

include center in
/-- The unscaled nodal function has mass area/6 and its energy is
area times the mean squared norm of the three slopes. -/
theorem assembly :
    ∃ u : zeroGraph (Triangle.domain F.triangle),
      ⇑(valueZero _ u) =ᵐ[(Triangle.domain F.triangle).measure] F.height ∧
      ‖valueZero _ u‖^2 = Triangle.area F.triangle / 6 ∧
      ‖gradZero _ u‖^2 = F.density * Triangle.area F.triangle := by
  let T := F.tent center
  obtain ⟨u, hv, hg⟩ := T.realization
  refine ⟨u, hv, ?_, ?_⟩
  · rw [norm_L2_sq _ hv, ← F.volume_domain]
    simp only [Real.norm_eq_abs, sq_abs]
    exact T.mass F.euler
  · rw [norm_L2_sq _ hg, ← F.volume_domain]
    simp only [Tent.gradient, LinearIsometryEquiv.norm_map]
    exact T.energy (v := F.moment) (F.slope_sq center)

end ShapeAnalysis.FEM.Frame
