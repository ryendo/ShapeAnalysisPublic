import ShapeAnalysis.Numerics.FEM.MeshData

/-! Midpoint subdivision with exact coverage and halving of all edge lengths. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

/-- The corner at vertex i. -/
def corner (i : Fin 3) : Frame where
  vertex j := AffineMap.lineMap (F.vertex i) (F.vertex j) (1/2:ℝ)
  weight j := (2:ℝ) • F.weight j - AffineMap.const ℝ Plane (if j = i then 1 else 0)
  node j k := by
    change 2 * F.weight j (AffineMap.lineMap (F.vertex i) (F.vertex k) (1/2:ℝ)) -
      (if j = i then 1 else 0) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,F.node,F.node]
    simp only [smul_eq_mul]
    split_ifs <;> norm_num
  total x := by
    change (∑ j, (2 * F.weight j x - (if j = i then 1 else 0))) = 1
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,F.total]
    norm_num
  reconstruct x := by
    have h := F.reconstruct x
    have ht := F.total x
    simp only [Fin.sum_univ_three] at h ht
    fin_cases i <;>
      simp +decide [Fin.sum_univ_three,AffineMap.lineMap_apply_module] <;>
      first
      | linear_combination (norm := module) h + ht • F.vertex 0
      | linear_combination (norm := module) h + ht • F.vertex 1
      | linear_combination (norm := module) h + ht • F.vertex 2

/-- The inner triangle, with vertex j at the midpoint opposite j. -/
def central : Frame where
  vertex j := AffineMap.lineMap (F.vertex (![1,2,0] j)) (F.vertex (![2,0,1] j)) (1/2:ℝ)
  weight j := AffineMap.const ℝ Plane 1 - (2:ℝ) • F.weight j
  node j k := by
    change 1 - 2 * F.weight j (AffineMap.lineMap _ _ (1/2:ℝ)) = _
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module,F.node,F.node]
    fin_cases j <;> fin_cases k <;> simp +decide <;> norm_num
  total x := by
    have h := F.total x
    rw [Fin.sum_univ_three] at h
    simp [Fin.sum_univ_three]
    linarith
  reconstruct x := by
    have h := F.reconstruct x
    have ht := F.total x
    simp only [Fin.sum_univ_three] at h ht
    simp [Fin.sum_univ_three,AffineMap.lineMap_apply_module]
    linear_combination (norm := module)
      h - ht • F.vertex 0 - ht • F.vertex 1 - ht • F.vertex 2

def quarter : Option (Fin 3) → Frame
  | none => F.central
  | some i => F.corner i

theorem corner_weight (i j : Fin 3) (x : Plane) :
    (F.corner i).weight j x = 2 * F.weight j x - (if j = i then 1 else 0) := rfl

theorem central_weight (i : Fin 3) (x : Plane) :
    F.central.weight i x = 1 - 2 * F.weight i x := rfl

private theorem sum_le {x} (hx : x ∈ F.hull) {i j : Fin 3} (hne : i ≠ j) :
    F.weight i x + F.weight j x ≤ 1 := by
  have h := F.mem_hull.mp hx
  have ht := F.total x
  rw [Fin.sum_univ_three] at ht
  fin_cases i <;> fin_cases j <;> simp at hne ⊢ <;> linarith [h 0,h 1,h 2]

theorem corner_sub (i : Fin 3) : (F.corner i).hull ⊆ F.hull := by
  intro x hx
  apply F.mem_hull.mpr
  intro j
  have h := (F.corner i).mem_hull.mp hx j
  rw [corner_weight] at h
  split_ifs at h <;> linarith

theorem central_sub : F.central.hull ⊆ F.hull := by
  intro x hx
  have h := F.central.mem_hull.mp hx
  simp only [central_weight] at h
  have ht := F.total x
  rw [Fin.sum_univ_three] at ht
  refine F.mem_hull.mpr fun i => ?_
  fin_cases i <;> simp <;> linarith [h 0,h 1,h 2]

theorem quarter_cover : (⋃ i, (F.quarter i).hull) = F.hull := by
  refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
  · cases i with
    | none => exact F.central_sub
    | some i => exact F.corner_sub i
  intro x hx
  apply mem_iUnion.mpr
  by_cases h : ∀ i, F.weight i x ≤ 1/2
  · refine ⟨none,F.central.mem_hull.mpr fun i => ?_⟩
    rw [central_weight]
    linarith [h i]
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine ⟨some i,(F.corner i).mem_hull.mpr fun j => ?_⟩
  rw [corner_weight]
  split_ifs with e
  · rw [e]; linarith
  · linarith [F.mem_hull.mp hx j]

theorem quarter_disjoint {i j} (hne : i ≠ j) :
    Disjoint (Triangle.region (F.quarter i).triangle) (Triangle.region (F.quarter j).triangle) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have a := (F.quarter i).mem_region.mp hi
  have b := (F.quarter j).mem_region.mp hj
  cases i <;> cases j
  · exact hne rfl
  · rename_i j
    specialize a j; specialize b j
    simp only [quarter,corner_weight,central_weight,if_true] at a b
    linarith
  · rename_i i
    specialize a i; specialize b i
    simp only [quarter,corner_weight,central_weight,if_true] at a b
    linarith
  · rename_i i j
    have h := F.sum_le (F.corner_sub i (interior_subset hi)) (show i ≠ j from fun e => hne (e ▸ rfl))
    specialize a i; specialize b j
    simp only [quarter,corner_weight,if_true] at a b
    linarith

theorem quarter_measure :
    (Triangle.domain F.triangle).measure = Measure.sum (fun i =>
      (Triangle.domain (F.quarter i).triangle).measure) := by
  let U := fun i => Triangle.region (F.quarter i).triangle
  have ht : Triangle.region F.triangle =ᵐ[volume] ⋃ i, U i := by
    refine F.hull_ae.symm.trans ?_
    rw [← F.quarter_cover]
    filter_upwards [ae_all_iff.mpr (fun i => (F.quarter i).hull_ae)] with x hx
    apply propext
    change x ∈ (⋃ i, (F.quarter i).hull) ↔ x ∈ ⋃ i, U i
    simp only [mem_iUnion]
    exact exists_congr (fun i => Iff.of_eq (hx i))
  exact (Measure.restrict_congr_set ht).trans
    (Measure.restrict_iUnion (fun _ _ h => F.quarter_disjoint h)
      (fun _ => (Triangle.region_open _).measurableSet))

theorem central_vertex (i : Fin 3) :
    F.central.vertex i = (1/2:ℝ) • (∑ j, F.vertex j) - (1/2:ℝ) • F.vertex i := by
  fin_cases i <;> simp [central,AffineMap.lineMap_apply_module,Fin.sum_univ_three] <;> module

theorem half_length (q : Option (Fin 3)) (i j : Fin 3) :
    ‖(F.quarter q).vertex i - (F.quarter q).vertex j‖ =
      ‖F.vertex i - F.vertex j‖/2 := by
  cases q with
  | none =>
    rw [quarter,central_vertex,central_vertex,sub_sub_sub_cancel_left,← smul_sub,norm_smul,
      norm_sub_rev,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  | some k =>
    change ‖AffineMap.lineMap (F.vertex k) (F.vertex i) (1/2:ℝ) -
      AffineMap.lineMap (F.vertex k) (F.vertex j) (1/2:ℝ)‖ = _
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,add_sub_add_left_eq_sub,
      ← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring

theorem edge_bound {h : ℝ} (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ h)
    {x y} (hx : x ∈ Triangle.region F.triangle) (hy : y ∈ Triangle.region F.triangle) :
    ‖y-x‖ ≤ h := by
  have hb : Bornology.IsBounded F.hull :=
    ((Set.finite_range F.vertex).isCompact_convexHull ℝ).isBounded
  rw [← dist_eq_norm]
  refine (Metric.dist_le_diam_of_mem hb (interior_subset hy) (interior_subset hx)).trans ?_
  rw [hull,convexHull_diam]
  apply Metric.diam_le_of_forall_dist_le ((norm_nonneg _).trans (hd 0 0))
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rw [dist_eq_norm]
  exact hd i j

end ShapeAnalysis.FEM.Frame
