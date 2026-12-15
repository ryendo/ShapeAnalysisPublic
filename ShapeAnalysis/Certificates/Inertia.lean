import ShapeAnalysis.Certificates.Intval2Lean

/-! Inertia certificates as statements about trial spaces, including singular endpoints. -/
noncomputable section
open Intval2Lean Matrix
namespace ShapeAnalysis.Verified

variable {n k : ℕ}

/-- At most n-k negative directions leave k independent nonnegative ones.
The nullspace is allowed to contribute all k directions. -/
theorem trial_of_inertia (M : Reals n n) (h : Indexed.negIndex M + k ≤ n) :
    ∃ f : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ), Function.Injective f ∧
      ∀ x, 0 ≤ f x ⬝ᵥ M.mulVec (f x) := by
  let Q := M.toQuadraticForm'
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨w, he⟩ := Q.equivalent_weightedSumSquares
  let s := {i | w i < 0}
  have hs : Indexed.negIndex M = s.ncard :=
    he.sigNeg_eq.trans QuadraticForm.sigNeg_weightedSumSquares
  have hn : s.ncard + sᶜ.ncard = n := by
    rw [Set.ncard_add_ncard_compl, Nat.card_fin, Module.finrank_pi, Fintype.card_fin]
  let U := Pi.spanSubset ℝ sᶜ
  have dim : Module.finrank ℝ (Fin k → ℝ) ≤ Module.finrank ℝ U := by
    rw [Module.finrank_pi, Fintype.card_fin, show Module.finrank ℝ U = sᶜ.ncard from Pi.dim_spanSubset]
    omega
  obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.mp dim
  obtain ⟨e⟩ := he
  refine ⟨e.symm.toLinearEquiv.toLinearMap.comp (U.subtype.comp g),
    e.symm.injective.comp (U.subtype_injective.comp hg), ?_⟩
  intro x
  suffices hh : 0 ≤ Q (e.symm (g x)) by
    simp only [Q, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply'] at hh
    exact hh
  rw [e.symm.map_app, QuadraticMap.weightedSumSquares_apply]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : i ∈ sᶜ
  · exact smul_nonneg (le_of_not_gt (show ¬w i < 0 from hi)) (mul_self_nonneg _)
  · rw [Pi.mem_spanSubset_iff.mp (g x).property i hi]
    simp

/-- A k-dimensional trial space cannot map entirely into the negative cone.
A vector in the kernel of f also works. -/
theorem witness_of_inertia {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (M : Reals n n) (h : Indexed.negIndex M < Module.finrank ℝ E)
    (f : E →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ x, x ≠ 0 ∧ 0 ≤ f x ⬝ᵥ M.mulVec (f x) := by
  by_contra! hn
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra hx'
    have hh := hn x hx'
    simp [hx] at hh
  apply h.not_ge
  rw [← LinearMap.finrank_range_of_inj hf]
  apply le_sigNeg_of_negDef
  rintro ⟨_, x, rfl⟩ hx
  have hne : x ≠ 0 := by
    rintro rfl
    exact hx (Subtype.ext (map_zero f))
  simp only [QuadraticMap.restrict_apply, _root_.neg_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  change 0 < -(f x ⬝ᵥ M.mulVec (f x))
  exact neg_pos.mpr (hn x hne)

end ShapeAnalysis.Verified
