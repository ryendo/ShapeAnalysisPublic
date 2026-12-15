import ShapeAnalysis.Spectrum.ModeCount
import ShapeAnalysis.Spectrum.Comparison

/-! Spectral partitions and the counting argument for nodal restrictions. -/
open SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} {Ω : EuclideanDomain d} {k : SpectralIndex}

private theorem squared_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (f : Fin n → E) (c : Fin n → ℝ)
    (h : ∀ i j, i ≠ j → inner ℝ (f i) (f j) = 0) :
    ‖∑ i, c i • f i‖^2 = ∑ i, c i ^ 2 * ‖f i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  · intro j _ hji
    rw [real_inner_smul_left,real_inner_smul_right,h i j hji.symm,mul_zero,mul_zero]
  · simp

/-- Orthogonality in both forms is sufficient. This also applies to
disjointly supported test functions whose weak gradients have disjoint supports. -/
theorem partition_upper (u : Fin k.val → zeroGraph Ω)
    (hn : ∀ i, valueZero Ω (u i) ≠ 0)
    (hm : ∀ i j, i ≠ j → inner ℝ (valueZero Ω (u i)) (valueZero Ω (u j)) = 0)
    (hg : ∀ i j, i ≠ j → inner ℝ (gradZero Ω (u i)) (gradZero Ω (u j)) = 0)
    {r : ℝ} (he : ∀ i, ‖gradZero Ω (u i)‖^2 ≤ r * ‖valueZero Ω (u i)‖^2) :
    level Ω k ≤ r := by
  let T : (Fin k.val → ℝ) →ₗ[ℝ] zeroGraph Ω :=
    ∑ i, (LinearMap.proj i).smulRight (u i)
  have ht (c) : T c = ∑ i, c i • u i := by simp [T,LinearMap.sum_apply]
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro c hc
    have h := congrArg (valueZero Ω) hc
    rw [ht,map_sum,map_zero] at h
    simp only [map_smul] at h
    funext i
    have hv := congrArg (fun z => inner ℝ (valueZero Ω (u i)) z) h
    rw [inner_zero_right,inner_sum,Finset.sum_eq_single i] at hv
    · rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hv
      exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn i)))
    · intro j _ hji
      rw [real_inner_smul_right,hm i j hji.symm,mul_zero]
    · simp
  refine upper_of_injection Ω T hi (by simp) ?_
  intro c hc
  have hn' := (map_ne_zero_iff _ (Pullback.value_injective Ω)).mpr ((map_ne_zero_iff T hi).mpr hc)
  rw [Pullback.quotient,div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn')),ht]
  simp only [map_sum,map_smul]
  rw [squared_sum _ _ hg,squared_sum _ _ hm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (he i) (sq_nonneg (c i))).trans_eq
    (mul_left_comm _ _ _)

/-- Count through the last occurrence of a repeated eigenvalue. Constructing
the Sobolev restrictions to nodal domains is a separate analytic step. -/
theorem nodal_count (u : Fin k.val → zeroGraph Ω)
    (hn : ∀ i, valueZero Ω (u i) ≠ 0)
    (hm : ∀ i j, i ≠ j → inner ℝ (valueZero Ω (u i)) (valueZero Ω (u j)) = 0)
    (hg : ∀ i j, i ≠ j → inner ℝ (gradZero Ω (u i)) (gradZero Ω (u j)) = 0)
    {r : ℝ} (he : ∀ i, ‖gradZero Ω (u i)‖^2 = r * ‖valueZero Ω (u i)‖^2) :
    k.val ≤ (compactProblem Ω).countLE r :=
  ((compactProblem Ω).level_le_iff ⟨k,valid Ω k⟩ r).mp (partition_upper u hn hm hg (fun i => (he i).le))

end ShapeAnalysis.SpecGeo
