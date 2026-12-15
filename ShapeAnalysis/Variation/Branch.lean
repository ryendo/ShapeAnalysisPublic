import ShapeAnalysis.Variation.Second

/-! Recover a differentiable family from a stable linear equation with a fixed load. -/
noncomputable section
open Filter Topology Set
namespace ShapeAnalysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : ℝ → E →L[ℝ] F} {c : ℝ} {b : F} {z : ℝ → E}

/-- Stability with half the original lower bound persists in a norm ball. -/
theorem stable_near {S T : E →L[ℝ] F} (hs : ∀ x, c*‖x‖ ≤ ‖S x‖)
    (ht : ‖T-S‖ ≤ c/2) (x : E) : c/2*‖x‖ ≤ ‖T x‖ := by
  have h := ((T-S).le_opNorm x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  rw [sub_apply,norm_sub_rev] at h
  linarith only [hs x,h,norm_le_norm_sub_add (S x) (T x)]

theorem solution_continuous {s : ℝ} (hc : 0 < c) (hs : ContinuousAt H s)
    (hl : ∀ᶠ t in 𝓝 s, ∀ x, c*‖x‖ ≤ ‖H t x‖) (hz : ∀ᶠ t in 𝓝 s, H t (z t) = b) :
    ContinuousAt z s := by
  let _ : ContinuousEval (E →L[ℝ] F) E F := ⟨continuous_fst.clm_apply continuous_snd⟩
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t => ‖H s (z s) - H t (z s)‖/c) (𝓝 s) (𝓝 0) := by
    simpa using! (((tendsto_const_nhds (x := H s (z s))).sub
      (hs.tendsto.eval (tendsto_const_nhds (x := z s)))).norm.div_const c)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [hl,hz] with t h ht'
  rw [le_div_iff₀ hc,mul_comm,hz.self_of_nhds,← ht',← map_sub]
  exact h _

/-- The derivative is obtained as a limit in the closed range of H(0). -/
theorem solution_derivative [CompleteSpace E] {D : E →L[ℝ] F}
    (hc : 0 < c) (hl : ∀ x, c*‖x‖ ≤ ‖H 0 x‖)
    (hd : HasDerivAt H D 0) (hz : ∀ᶠ t in 𝓝 0, H t (z t) = b)
    (h : ContinuousAt z 0) :
    ∃ w, HasDerivAt z w 0 ∧ H 0 w = -D (z 0) := by
  let _ : ContinuousEval (E →L[ℝ] F) E F := ⟨continuous_fst.clm_apply continuous_snd⟩
  have ha : AntilipschitzWith c⁻¹.toNNReal (H 0) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    rw [Real.coe_toNNReal _ (inv_pos.mpr hc).le,le_inv_mul_iff₀ hc]
    exact hl x
  have ht : Tendsto (H 0 ∘ slope z 0) (𝓝[≠] 0) (𝓝 (-D (z 0))) := by
    refine (hd.tendsto_slope.eval (h.tendsto.mono_left nhdsWithin_le_nhds)).neg.congr' ?_
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with t ht
    simp only [Function.comp_apply,slope_def_module,smul_apply,sub_apply,map_smul,map_sub,
      ht,hz.self_of_nhds,← smul_neg,neg_sub]
  obtain ⟨w,hw⟩ := (ha.isClosed_range (H 0).uniformContinuous).mem_of_tendsto ht
    (Eventually.of_forall fun t => mem_range_self _)
  refine ⟨w,hasDerivAt_iff_tendsto_slope.mpr ?_,hw⟩
  rw [(ha.isEmbedding (H 0).continuous).tendsto_nhds_iff,hw]
  exact ht

end ShapeAnalysis
