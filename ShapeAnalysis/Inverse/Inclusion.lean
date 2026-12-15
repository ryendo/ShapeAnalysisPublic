import ShapeAnalysis.Analysis.Transmission

/-! Inverse tests for ordered inclusions by a scalar compliance observation. -/
open SpectralGeometry
namespace ShapeAnalysis.Transmission
variable {d : ℕ} {Ω : EuclideanDomain d} [S : InteriorSobolevRealization Ω]
  {D E : Inclusion Ω} {α β : ℝ} {u v : S.H10} {f : EuclideanL2 Ω}

/-- The energy contrast in the difference of inclusions is bounded by the
drop in compliance for the same source. -/
theorem compliance_drop (ha : 0 < α) (hb : 0 < β)
    (hu : ∀ w, energy D α β u w = inner ℝ f (S.toL2H10 w))
    (hv : ∀ w, energy E α β v w = inner ℝ f (S.toL2H10 w)) :
    (β - α) * (‖cut E (gradient0 Ω v)‖^2 - ‖cut D (gradient0 Ω v)‖^2) ≤
        inner ℝ f (S.toL2H10 u) - inner ℝ f (S.toL2H10 v) := by
  have hs : energy D α β v u = energy D α β u v := by
    simp only [energy,Sobolev.squareForm,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,
      add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
    rw [real_inner_comm _ (gradient0 Ω u),real_inner_comm _ ((restrictGrad D) (gradient0 Ω u))]
  obtain ⟨c,hc,h⟩ := coercive D α β ha hb
  have h0 := (mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).trans (h (u-v))
  simp only [map_sub,sub_apply,hs,hu] at h0
  rw [energy_diag] at h0
  have he := hv v
  rw [energy_diag] at he
  linarith

/-- For ordered candidates a positive interior energy difference separates
the observations, with an explicit margin that can absorb noise. -/
theorem ordered_separation (ha : 0 < α) (hab : α < β) (h : D.region ⊆ E.region)
    (hu : ∀ w, energy D α β u w = inner ℝ f (S.toL2H10 w))
    (hv : ∀ w, energy E α β v w = inner ℝ f (S.toL2H10 w))
    (ne : ‖cut D (gradient0 Ω v)‖ ≠ ‖cut E (gradient0 Ω v)‖) :
    inner ℝ f (S.toL2H10 v) < inner ℝ f (S.toL2H10 u) := by
  have ht := (cut_mono D E h (gradient0 Ω v)).lt_of_ne ne
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hab)
    (sub_pos.mpr (pow_lt_pow_left₀ ht (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)))).trans_le
    (compliance_drop ha (ha.trans hab) hu hv))

end ShapeAnalysis.Transmission
