import ShapeAnalysis.Numerics.FEM.CellLoads
import ShapeAnalysis.Certificates.Inertia
import ShapeAnalysis.Spectrum.Comparison

/-! Dual min-max bound using only cell data and equilibrated fluxes.
The error of a conforming Ritz projection does not enter this estimate. -/
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix
noncomputable section
namespace ShapeAnalysis.FEM.Cells
variable {Ω : EuclideanDomain 2} {m : ℕ} (S : Cells Ω m)

theorem projection {h : ℝ} (hd : S.Width h) :
    ∃ p : zeroGraph Ω →ₗ[ℝ] (Fin m → ℝ), ∀ w,
      inner ℝ (S.load (p w)) (valueZero Ω w) = ‖S.load (p w)‖^2 ∧
      ‖valueZero Ω w‖^2 ≤ ‖S.load (p w)‖^2 + h^2 * ‖gradZero Ω w‖^2 := by
  let U := S.load.range
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective
    S.load.rangeRestrict S.load.range_rangeRestrict
  let p := g.comp (U.orthogonalProjectionOnto.toLinearMap.comp (valueZero Ω).toLinearMap)
  refine ⟨p,fun w => ?_⟩
  let f := valueZero Ω w
  have hp : S.load (p w) = U.starProjection f :=
    congrArg Subtype.val (LinearMap.congr_fun hg (U.orthogonalProjectionOnto f))
  have hi : inner ℝ (S.load (p w)) (f - S.load (p w)) = 0 := by
    rw [hp]
    exact (U.mem_orthogonal _).mp (U.sub_starProjection_mem_orthogonal f)
      _ (U.orthogonalProjectionOnto f).property
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at hi
  refine ⟨hi,?_⟩
  obtain ⟨z,hz⟩ := S.approximation hd w
  have he : ‖f - S.load (p w)‖^2 ≤ h^2 * ‖gradZero Ω w‖^2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hz
    rw [hp, U.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩ (⟨S.load z,z,rfl⟩ : U)
  rw [norm_sub_sq_real, real_inner_comm, hi] at he
  change ‖f‖^2 ≤ _
  linarith

/-- A single inertia test on a flux Gram matrix controls the continuous
eigenvalue at any rank. No independence of flux columns is required. -/
theorem dual_lower {h c : ℝ} (hd : S.Width h) (hc : 0 ≤ c) (hp : 0 < h^2+c)
    (flux : (Fin m → ℝ) →ₗ[ℝ] EuclideanGradL2 Ω)
    (balance : ∀ z w, inner ℝ (flux z) (gradZero Ω w) = inner ℝ (S.load z) (valueZero Ω w))
    (G : Reals m m) (gram : ∀ z, ‖flux z‖^2 = z ⬝ᵥ G.mulVec z)
    (k : SpectralIndex) (index : Indexed.negIndex (c • S.mass - G) < k.val) :
    1 / (h^2+c) ≤ SpecGeo.level Ω k := by
  obtain ⟨p,hp'⟩ := S.projection hd
  apply SpecGeo.lower_of_trials
  intro L
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  have ht : Indexed.negIndex (c • S.mass - G) < Module.finrank ℝ L.carrier := by
    rw [Module.finrank_eq_card_basis L.basis, Fintype.card_fin]
    exact index
  obtain ⟨u,hu,he⟩ := Verified.witness_of_inertia _ ht (p.comp L.carrier.subtype)
  refine ⟨u,hu,?_⟩
  let w := u.val
  let z := p w
  have hg : ‖flux z‖^2 ≤ c * ‖S.load z‖^2 := by
    rw [gram,S.load_mass]
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] at he
    exact he
  obtain ⟨hi,hs⟩ := hp' w
  have hb : ‖S.load z‖^2 ≤ c * ‖gradZero Ω w‖^2 := by
    by_cases hz : S.load z = 0
    · rw [hz,norm_zero,zero_pow (by decide)]; positivity
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (flux z) (gradZero Ω w))
    rw [balance,show inner ℝ (S.load z) (valueZero Ω w) = ‖S.load z‖^2 from hi] at hcs
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    calc
      _ ≤ (‖flux z‖ * ‖gradZero Ω w‖)^2 := by
        rw [← sq]; exact pow_le_pow_left₀ (sq_nonneg _) hcs 2
      _ ≤ c * ‖S.load z‖^2 * ‖gradZero Ω w‖^2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
      _ = _ := by ring
  have hv : valueZero Ω w ≠ 0 := L.gamma_ne_zero u hu
  change 1 / (h^2+c) ≤ variationalRayleighQuotient (SpecGeo.problem Ω) w
  rw [SpecGeo.Pullback.quotient,div_le_div_iff₀ hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))]
  change ‖valueZero Ω w‖^2 ≤ ‖S.load z‖^2 + _ at hs
  linarith

end ShapeAnalysis.FEM.Cells
