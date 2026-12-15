import ShapeAnalysis.Numerics.FEM.ReferenceBounds

/-! Independent normalization of the physical element matrices. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean
namespace ShapeAnalysis.FEM.Reference

def square : Set Plane := {x | ∀ i, x i ∈ Ioo (-1 : ℝ) 2}

theorem square_area : volume.real square = 9 := by
  have hop : IsOpen square := by
    unfold square
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous
  have he : WithLp.toLp 2 ⁻¹' square =
      Set.univ.pi (fun _ : Fin 2 => Ioo (-1 : ℝ) 2) := by
    ext x
    simp [square, Set.mem_pi]
  rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    hop.measurableSet.nullMeasurableSet, he, Real.volume_pi_Ioo (a := fun _ => -1) (b := fun _ => 2)]
  norm_num [Fin.prod_univ_two, ENNReal.toReal_mul]

theorem area : Triangle.area frame.triangle = 9/2 := by
  let U := Triangle.region frame.triangle
  let r := fun x : Plane => point 1 1 - x
  have flip (x) : r x ∈ U ↔ x 0 < 2 ∧ x 1 < 2 ∧ 1 < x 0 + x 1 := by
    unfold U
    rw [coords]
    simp [r]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have disj : Disjoint U (r ⁻¹' U) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact ((coords x).mp hx).2.2.not_ge ((flip x).mp hy).2.2.le
  have he : square =ᵐ[volume] (U ∪ r ⁻¹' U : Set Plane) := by
    have hn : ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier frame.hull := by
      rw [ae_iff]
      simpa [Frame.hull] using (convex_convexHull ℝ (range frame.vertex)).addHaar_frontier volume
    filter_upwards [hn] with x hx
    apply propext
    change x ∈ square ↔ x ∈ U ∪ r ⁻¹' U
    have hs : x ∈ square ↔ (-1 < x 0 ∧ x 0 < 2) ∧ (-1 < x 1 ∧ x 1 < 2) := by
      simp [square, Fin.forall_fin_succ]
    rw [hs, mem_union, mem_preimage, flip]
    constructor
    · rintro ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩
      rcases lt_or_ge 1 (x 0 + x 1) with h|h
      · exact Or.inr ⟨h₁,h₃,h⟩
      left
      by_contra ho
      apply hx
      refine ⟨subset_closure (frame.mem_hull.mpr ?_), ho⟩
      intro i
      fin_cases i <;> simp [frame, coord, faces, px, py] <;> linarith
    · rintro (h | ⟨ha,hb,hc⟩)
      · obtain ⟨h₀,h₁,h₂⟩ := (coords _).mp h
        exact ⟨⟨h₀, by linarith⟩, ⟨h₁, by linarith⟩⟩
      · exact ⟨⟨by linarith,ha⟩,⟨by linarith,hb⟩⟩
  have hm : MeasurableSet U := (Triangle.region_open _).measurableSet
  have hmp : MeasurePreserving r volume volume := volume.measurePreserving_sub_left _
  have hfin := (Triangle.region_bounded frame.triangle).measure_lt_top (μ := volume)
  have hv := square_area
  rw [measureReal_def, measure_congr he, measure_union disj (hmp.measurable hm),
    hmp.measure_preimage hm.nullMeasurableSet, ENNReal.toReal_add hfin.ne hfin.ne] at hv
  change (volume U).toReal = _
  linarith

theorem matrices :
    frame.pencil.A = Matrix.diagonal (fun _ => (6:ℝ)) ∧
      frame.pencil.B = Matrix.diagonal (fun _ => (3/4:ℝ)) := by
  norm_num [Frame.pencil, area, density]

theorem nodal_function :
    ∃ u : zeroGraph domain, ⇑(valueZero _ u) =ᵐ[domain.measure] frame.height ∧
      ‖valueZero _ u‖^2 = 3/4 ∧ ‖gradZero _ u‖^2 = 6 := by
  simpa only [area, density, show (9/2:ℝ)/6 = 3/4 by norm_num, show (4/3:ℝ)*(9/2) = 6 by norm_num]
    using frame.assembly center

end ShapeAnalysis.FEM.Reference
