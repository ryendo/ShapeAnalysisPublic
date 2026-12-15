import ShapeAnalysis.Numerics.FEM.Refinement

/-! A direct continuum lower bound above the dimension of the cell data. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM
namespace Cells
variable {Ω : EuclideanDomain 2} {m : ℕ} (S : Cells Ω m)

/-- More trial directions than cell averages give a function with vanishing
mean on each cell. No numerical flux certificate is needed for this estimate. -/
theorem high_level {h : ℝ} (hh : 0 < h) (hd : S.Width h)
    {k : SpectralIndex} (hk : m < k.val) : 1/h^2 ≤ SpecGeo.level Ω k := by
  apply SpecGeo.lower_of_trials
  intro L
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  let T : L.carrier →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i =>
    (innerₗ _ (S.basis i)).comp ((valueZero Ω).toLinearMap.comp L.carrier.subtype)
  have hn : ¬ Function.Injective T := by
    intro hi
    have he := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_eq_card_basis L.basis, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin] at he
    exact hk.not_ge he
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  refine ⟨x,hne,?_⟩
  let w : zeroGraph Ω := x.val
  obtain ⟨z,hz⟩ := S.approximation hd w
  have hp : inner ℝ (S.load z) (valueZero Ω w) = 0 := by
    rw [S.load_apply, sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    rw [real_inner_smul_left]
    exact mul_eq_zero_of_right _ (show inner ℝ (S.basis i) (valueZero Ω w) = 0 from congrFun hx i)
  rw [norm_sub_sq_real,real_inner_comm,hp] at hz
  have hv := (map_ne_zero_iff _ (SpecGeo.Pullback.value_injective Ω)).mpr
    (show w ≠ 0 from fun e => hne (Subtype.ext e))
  change 1/h^2 ≤ variationalRayleighQuotient (SpecGeo.problem Ω) w
  rw [SpecGeo.Pullback.quotient,div_le_div_iff₀ (by positivity)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))]
  linarith only [hz,sq_nonneg ‖S.load z‖]

end Cells

namespace Reference

theorem spectral_tail (n : ℕ) {k : SpectralIndex} (hk : 4^n < k.val) :
    4^n / (18:ℝ) ≤ Triangle.eigenvalue frame.triangle k := by
  have h := (frame.grid n).high_level (by positivity : 0 < Real.sqrt 18 / 2^n)
    (frame.grid_width edges n) hk
  rw [div_pow,Real.sq_sqrt (by norm_num),← pow_mul,mul_comm n,pow_mul,one_div,inv_div] at h
  norm_num at h
  exact h

end Reference
end ShapeAnalysis.FEM
