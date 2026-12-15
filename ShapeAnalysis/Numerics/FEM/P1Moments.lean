import ShapeAnalysis.Numerics.FEM.Refinement

/-! Area and barycentric moments of an arbitrary triangle by midpoint subdivision. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

abbrev dom := Triangle.domain F.triangle

private def ratio : Option (Fin 3) → ℝ
  | none => -(1/2)
  | some _ => 1/2

private def shift : Option (Fin 3) → Plane
  | none => (1/2:ℝ) • ∑ i, F.vertex i
  | some i => (1/2:ℝ) • F.vertex i

private def chart (q : Option (Fin 3)) (x : Plane) := ratio q • x + F.shift q

private theorem chart_weight (q : Option (Fin 3)) (i) (x) :
    (F.quarter q).weight i (F.chart q x) = F.weight i x := by
  have e (y) : F.weight i y = (F.weight i).linear y + F.weight i 0 :=
    congrFun (F.weight i).decomp y
  have h (j) : (F.weight i).linear (F.vertex j) =
      (if i = j then 1 else 0) - F.weight i 0 := by
    rw [← F.node]; linarith [e (F.vertex j)]
  cases q with
  | some j =>
    rw [quarter,corner_weight,e,e x]
    simp only [chart,shift,ratio,map_add,map_smul,h,smul_eq_mul]
    ring
  | none =>
    rw [quarter,central_weight,e,e x]
    simp [chart,shift,ratio,map_sum,h,Finset.sum_sub_distrib]
    ring

private theorem chart_integral (q : Option (Fin 3)) (f : Plane → ℝ) :
    (∫ x, f (F.chart q x) ∂F.dom.measure) =
      4 * ∫ x, f x ∂(F.quarter q).dom.measure := by
  let U := Triangle.region (F.quarter q).triangle
  have he : F.chart q ⁻¹' U = Triangle.region F.triangle := by
    ext x
    simp only [mem_preimage,U,mem_region,F.chart_weight]
  change (∫ x in Triangle.region F.triangle, (f ∘ F.chart q) x) = 4 * ∫ x in U, f x
  rw [← integral_indicator (Triangle.region_open _).measurableSet,← he,
    ← integral_indicator (show MeasurableSet U from (Triangle.region_open _).measurableSet)]
  simp only [Set.indicator_comp_right]
  have h := Measure.integral_comp_smul (volume : Measure Plane)
    (fun y => U.indicator f (y + F.shift q)) (ratio q)
  rw [integral_add_right_eq_self] at h
  have hr : |(ratio q ^ Module.finrank ℝ Plane)⁻¹| = 4 := by
    cases q <;> norm_num [ratio,Plane]
  rw [hr,smul_eq_mul] at h
  exact h

theorem quarter_area (q : Option (Fin 3)) :
    Triangle.area (F.quarter q).triangle = Triangle.area F.triangle / 4 := by
  have h := F.chart_integral q (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one,dom,volume_domain] at h
  linarith

theorem leaf_area (d : ℕ) (j : Fin (4^d)) :
    Triangle.area (F.leaf d j).triangle = Triangle.area F.triangle / 4^d := by
  induction d generalizing F with
  | zero => simp [leaf]
  | succ d ih =>
    rw [leaf,ih,F.quarter_area,pow_succ]
    ring

private theorem quarter_sum {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x, ∑ q, f (F.chart q x) ∂F.dom.measure) = 4 * ∫ x, f x ∂F.dom.measure := by
  have he : (∫ x, f x ∂F.dom.measure) = ∑ q, ∫ x, f x ∂(F.quarter q).dom.measure := by
    rw [dom,F.quarter_measure,Measure.sum_fintype,integral_finsetSum_measure]
    intro i _
    exact int_cont _ hf
  rw [integral_finsetSum,he,Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => F.chart_integral i f
  intro q _
  exact int_cont _ (hf.comp (by unfold chart; fun_prop))

private theorem products (i j : Fin 3) (x : Plane) :
    ∑ q, F.weight i (F.chart q x) * F.weight j (F.chart q x) =
    F.weight i x * F.weight j x + (1 + if i = j then (1:ℝ) else 0)/4 := by
  have a (l k) : F.weight l (F.chart (some k) x) =
      (F.weight l x + if l = k then (1:ℝ) else 0)/2 := by
    have h := F.chart_weight (some k) l x
    rw [quarter,corner_weight] at h
    linarith
  have b (l) : F.weight l (F.chart none x) = (1 - F.weight l x)/2 := by
    have h := F.chart_weight none l x
    rw [quarter,central_weight] at h
    linarith
  rw [Fintype.sum_option,Fin.sum_univ_three]
  simp only [a,b]
  fin_cases i <;> fin_cases j <;> simp +decide <;> ring

theorem weight_product (i j : Fin 3) :
    (∫ x, F.weight i x * F.weight j x ∂F.dom.measure) =
      Triangle.area F.triangle / 12 * (1 + if i = j then (1:ℝ) else 0) := by
  have hc : Continuous (fun x => F.weight i x * F.weight j x) := (F.weight i).continuous_of_finiteDimensional.mul
    (F.weight j).continuous_of_finiteDimensional
  have h := F.quarter_sum hc
  simp only [products] at h
  rw [integral_add (int_cont _ hc) (integrable_const _),integral_const,smul_eq_mul,
    dom,volume_domain] at h
  unfold dom
  linarith

end ShapeAnalysis.FEM.Frame
