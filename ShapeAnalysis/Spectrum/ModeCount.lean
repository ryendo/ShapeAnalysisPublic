import ShapeAnalysis.Spectrum.SpecGeo

/-! Count variational levels, with multiplicities, from a total orthogonal family. -/
noncomputable section
open Set SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} (Ω : EuclideanDomain d)

/-- Canonical compact realization, with the same variational problem as `level`. -/
def compactProblem : CompactVariationalEigenproblem (zeroGraph Ω) (EuclideanL2 Ω) :=
  let _ := realization Ω
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  dirichletProblem Ω

/-- Only admissible labels matter. Different labels may have identical levels. -/
structure ModeFamily (ι : Type*) where
  admissible : ι → Prop
  energy : ι → ℝ
  state : ι → zeroGraph Ω
  solution (i) : admissible i → state i ∈ variationalSolutionSpace (problem Ω) (energy i)
  nonzero (i) : admissible i → valueZero Ω (state i) ≠ 0
  orthogonal (i j) : admissible i → admissible j → i ≠ j →
    inner ℝ (valueZero Ω (state i)) (valueZero Ω (state j)) = 0
  total (w : EuclideanL2 Ω) : (∀ i, admissible i → inner ℝ w (valueZero Ω (state i)) = 0) → w = 0

namespace ModeFamily
variable {Ω} {ι : Type*} (F : ModeFamily Ω ι)

theorem outside (s : Set ℝ) {i} (hi : F.admissible i) (he : F.energy i ∉ s)
    {x} (hx : x ∈ (compactProblem Ω).spectralBand s) :
    inner ℝ (valueZero Ω (F.state i)) (valueZero Ω x) = 0 := by
  let T := (innerₗ _ (valueZero Ω (F.state i))).comp (valueZero Ω).toLinearMap
  have h : (compactProblem Ω).spectralBand s ≤ LinearMap.ker T := by
    refine iSup_le fun r y hy => ?_
    exact (compactProblem Ω).mass_orthogonal
      (show F.energy i ≠ r.val from fun e => he (e.symm ▸ r.property)) (F.solution i hi) hy
  exact h hx

/-- A finite list with an exact membership test determines the rank of the
whole spectral band. Orthogonality within repeated eigenspaces is required. -/
theorem count (s : Set ℝ) {r : ℝ} (hr : ∀ t ∈ s, t ≤ r)
    (E : Finset ι) (he : ∀ i, i ∈ E ↔ F.admissible i ∧ F.energy i ∈ s) :
    Module.finrank ℝ ((compactProblem Ω).spectralBand s) = E.card := by
  let S := (compactProblem Ω).spectralBand s
  let _ := (compactProblem Ω).band_finite hr
  let V := (valueZero Ω).toLinearMap.comp S.subtype
  have mem (i : E) := (he i).mp i.property
  apply le_antisymm
  · let T : S →ₗ[ℝ] (E → ℝ) := LinearMap.pi fun i =>
      (innerₗ _ (valueZero Ω (F.state i))).comp V
    have hi : Function.Injective T := by
      apply (injective_iff_map_eq_zero T).mpr
      intro x hx
      apply Subtype.ext
      by_contra hne
      apply (compactProblem Ω).band_mass_ne hr x.property hne
      apply F.total
      intro i hi
      rw [real_inner_comm]
      by_cases h : F.energy i ∈ s
      · exact congrFun hx ⟨i,(he i).mpr ⟨hi,h⟩⟩
      exact F.outside s hi h x.property
    simpa only [Module.finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi
  · let v : E → S := fun i => ⟨F.state i,
      (compactProblem Ω).solution_le_band (mem i).2 (F.solution i (mem i).1)⟩
    have hi : LinearIndependent ℝ v := by
      apply LinearIndependent.of_comp V
      exact linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
        (fun i => F.nonzero i (mem i).1)
        (fun i j hij => F.orthogonal i j (mem i).1 (mem j).1 (fun e => hij (Subtype.ext e)))
    simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank

/-- Every variational level has an admissible label. Completeness rules out
an additional eigenvalue orthogonal to the entire family. -/
theorem exists_energy (k : SpectralIndex) : ∃ i, F.admissible i ∧ level Ω k = F.energy i := by
  obtain ⟨r,hr,_,x,hx,eq⟩ := Dirichlet.all_levels Ω k
  have e : level Ω k = r := Option.some.inj ((level_spec Ω k).symm.trans hr)
  rw [e]
  by_contra! h
  apply hx
  apply F.total
  intro i hi
  exact (compactProblem Ω).mass_orthogonal (h i hi)
    (show x ∈ variationalSolutionSpace (problem Ω) r from eq) (F.solution i hi)

theorem level_le_iff (k : SpectralIndex) (r : ℝ) (E : Finset ι)
    (he : ∀ i, i ∈ E ↔ F.admissible i ∧ F.energy i ≤ r) :
    level Ω k ≤ r ↔ k.val ≤ E.card := by
  have h : (compactProblem Ω).countLE r = E.card :=
    F.count (Iic r) (r := r) (fun _ h => h) E he
  rw [← h]
  exact (compactProblem Ω).level_le_iff ⟨k,valid Ω k⟩ r

theorem level_eq_iff (k : SpectralIndex) (r : ℝ) (lower upper : Finset ι)
    (hl : ∀ i, i ∈ lower ↔ F.admissible i ∧ F.energy i < r)
    (hu : ∀ i, i ∈ upper ↔ F.admissible i ∧ F.energy i ≤ r) :
    level Ω k = r ↔ lower.card < k.val ∧ k.val ≤ upper.card := by
  have a : (compactProblem Ω).countLT r = lower.card :=
    F.count (Iio r) (r := r) (fun _ h => le_of_lt h) lower hl
  have b : (compactProblem Ω).countLE r = upper.card :=
    F.count (Iic r) (r := r) (fun _ h => h) upper hu
  rw [← a,← b]
  exact (compactProblem Ω).level_eq_iff ⟨k,valid Ω k⟩ r

end ModeFamily
end ShapeAnalysis.SpecGeo
