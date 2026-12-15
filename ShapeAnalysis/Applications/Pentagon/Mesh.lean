import ShapeAnalysis.Applications.Pentagon.Domain

/-! The two deleted cells support no interior hats. The physical stiffness
and mass forms on the pentagon therefore agree with the parent forms. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Matrix
open ShapeAnalysis.FEM ShapeAnalysis.FEM.Lattice ShapeAnalysis.Verified

namespace ShapeAnalysis.Pentagon

def E : Numbering 2 3 := enumerate 2

def hat (i : Fin 3) := T.frame.roof 2 (E.node i)

theorem inside (i : Fin 3) (x : Plane) (h : 0 < (hat i).f x) :
    x ∈ (Ω.carrier : Set Plane) := by
  obtain ⟨a,b,c⟩ := (coords x).mp (T.frame.roof_inside (E.interior i) _ h)
  have hu (j : Fin 3) : (E.node i j : ℝ) ≤ 2 := by
    exact_mod_cast (show E.node i j ≤ 2 by fin_cases i <;> fin_cases j <;> decide +kernel)
  have hb (j) := h.trans_le (T.frame.roof_bound 2 (E.node i) j x)
  have hh (j) : 4 * T.frame.weight j x < 3 := by
    have hj := hb j
    unfold Frame.gap at hj
    norm_num at hj
    linarith [le_abs_self (4 * T.frame.weight j x - E.node i j),hu j]
  exact ⟨a,b,c,by linarith [hh 0,(weights x).1],by linarith [hh 1,(weights x).2.1]⟩

theorem restrict_basis (i : Fin 3) :
    ∃ w : zeroGraph Ω, ⇑(valueZero Ω w) =ᵐ[Ω.measure] (hat i).hat ∧
      ⇑(gradZero Ω w) =ᵐ[Ω.measure] (hat i).grad := by
  apply (hat i).realization (inside i)
  intro x
  exact (T.frame.roof_bound 2 (E.node i) 0 x).trans (sub_le_self _ (abs_nonneg _))

def basis (i) := (restrict_basis i).choose

private theorem gram_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : Fin 3 → Lp V 2 Ω.measure} {v : Fin 3 → Lp V 2 T.frame.dom.measure}
    (w : Fin 3 → Plane → V) (hu : ∀ i, ⇑(u i) =ᵐ[Ω.measure] w i)
    (hv : ∀ i, ⇑(v i) =ᵐ[T.frame.dom.measure] w i)
    (hz : ∀ i x, (hat i).hat x = 0 → w i x = 0) :
    Matrix.gram ℝ u = Matrix.gram ℝ v := by
  ext i j
  rw [Matrix.gram_apply,Matrix.gram_apply,L2.inner_def,L2.inner_def]
  trans ∫ x, inner ℝ (w i x) (w j x) ∂Ω.measure
  · apply integral_congr_ae
    filter_upwards [hu i,hu j] with x hi hj
    rw [hi,hj]
  trans ∫ x, inner ℝ (w i x) (w j x) ∂T.frame.dom.measure
  · have hr : Ω.measure = T.frame.dom.measure.restrict (Ω.carrier : Set Plane) :=
      (Measure.restrict_restrict_of_subset sub).symm
    rw [hr]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hz i x (max_eq_right (not_lt.mp (fun h => hx (inside i x h)))),inner_zero_left]
  · apply integral_congr_ae
    filter_upwards [hv i,hv j] with x hi hj
    rw [hi,hj]

theorem stiffness : Matrix.gram ℝ (fun i => gradZero Ω (basis i)) = (T.frame.p1Pencil E).A := by
  refine Eq.trans ?_ (T.frame.stiffness_gram E).symm
  refine gram_eq (fun i => (hat i).grad) (fun i => (restrict_basis i).choose_spec.2)
    (fun i => T.frame.basis_grad (E.interior i)) ?_
  intro i x h
  simp [Roof.grad,(hat i).diff_zero h]

theorem mass : Matrix.gram ℝ (fun i => valueZero Ω (basis i)) = (T.frame.p1Pencil E).B := by
  refine Eq.trans ?_ (T.frame.mass_gram E).symm
  exact gram_eq (fun i => (hat i).hat) (fun i => (restrict_basis i).choose_spec.1)
    (fun i => T.frame.basis_value (E.interior i)) (fun _ _ h => h)

def space : Conforming Ω (T.frame.p1Pencil E) where
  embed := Fintype.linearCombination ℝ basis
  stiffness z := by
    rw [Fintype.linearCombination_apply,map_sum,← stiffness,← star_trivial z,
      star_dotProduct_gram_mulVec]
    simp only [star_trivial,map_smul,real_inner_self_eq_norm_sq]
  mass z := by
    rw [Fintype.linearCombination_apply,map_sum,← mass,← star_trivial z,
      star_dotProduct_gram_mulVec]
    simp only [star_trivial,map_smul,real_inner_self_eq_norm_sq]

end ShapeAnalysis.Pentagon
