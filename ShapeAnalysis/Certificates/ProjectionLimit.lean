import ShapeAnalysis.Certificates.FluxCorrection
import ShapeAnalysis.Applications.ReferenceTriangle.SineSpectrum

/-! A necessary lower bound on a uniform energy projection constant. -/
noncomputable section
open Real SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis
namespace Verified.Conforming
variable {d n m : ℕ} {Ω : EuclideanDomain d} {P : Pencil n}
  {V : Conforming Ω P} {C H K : ℝ}

/-- In an attained (n+1)-dimensional trial space, some nonzero direction
has zero Ritz projection. It gives a necessary bound for any certificate. -/
theorem error_floor (h : V.ErrorBound C) :
    1 / SpecGeo.level Ω ⟨n+1,Nat.succ_pos _⟩ ≤ C^2 := by
  let i : SpectralIndex := ⟨n+1,Nat.succ_pos _⟩
  obtain ⟨L,hL⟩ := SpecGeo.attained Ω i
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  let T := (V.ritz h).coeff.comp L.carrier.subtype
  have hd : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ L.carrier := by
    rw [Module.finrank_eq_card_basis L.basis,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨w,hw,hn⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt
    (f := T) hd)
  change (V.ritz h).coeff w.val = 0 at hw
  have he := (V.ritz h).error w.val
  rw [hw,map_zero,sub_zero] at he
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (show valueZero Ω w.val ≠ 0 from
    L.gamma_ne_zero w hn))
  have hu := hL w hn
  rw [SpecGeo.Pullback.quotient,div_le_iff₀ hp] at hu
  have hsq := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow] at hsq
  apply (div_le_iff₀ (SpecGeo.level_pos Ω i)).mpr
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul,mul_assoc]
  exact hsq.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg C))

theorem Reconstruction.floor (R : V.Reconstruction m H) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (h : ∀ x, ‖R.defect x‖^2 ≤ K * ‖R.load x‖^2) :
    1 / SpecGeo.level Ω ⟨n+1,Nat.succ_pos _⟩ ≤ H+K := by
  simpa only [Real.sq_sqrt (add_nonneg hh hk)] using error_floor (R.error hh hk h)

end Verified.Conforming
namespace FEM.Reference

/-- Refining the load mesh alone cannot drive the correction to zero
if the conforming space keeps just three degrees of freedom. -/
theorem correction_floor {P : Verified.Pencil 3} (V : Verified.Conforming domain P)
    (d : ℕ) {K : ℝ} (hk : 0 ≤ K)
    (hg : (K • (frame.grid d).mass - (corrected V d).gram).PosSemidef) :
    9 / (17*π^2) - 18/4^d ≤ K := by
  let R := corrected V d
  have h := R.floor (sq_nonneg _) hk
    (R.of_psd _ _ (frame.grid d).load_mass R.gram_eq hg)
  change 1 / Triangle.eigenvalue frame.triangle 4 ≤ (√18 / 2^d)^2 + K at h
  rw [Sine.exact_fourth,one_div,inv_div,div_pow,Real.sq_sqrt (by norm_num),
    ← pow_mul,mul_comm d,pow_mul] at h
  norm_num at h
  exact sub_le_iff_le_add'.mpr h

end FEM.Reference
end ShapeAnalysis
