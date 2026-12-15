import ShapeAnalysis.Schrodinger.WaterForce

/-! Strong continuity of the Coulomb field on a fixed trial. Move
coordinates with the pole only in the near part of the integral. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace ShapeAnalysis.Schrodinger

variable {v : Space → ℝ} {d : Space}

private def farPart (d : Space) (v : Space → ℝ) (t : ℝ) (x : Space) :=
  fieldDensity d t v x * min 1 (‖x-t • d‖^2)

private def nearPart (d : Space) (v : Space → ℝ) (t : ℝ) (x : Space) :=
  fieldDensity d t v (x+t • d) - farPart d v t (x+t • d)

private theorem far_bound (hd : ‖d‖ = 1) (v : Space → ℝ) (t : ℝ) (x : Space) :
    ‖farPart d v t x‖ ≤ v x^2 := by
  rw [farPart,norm_mul,Real.norm_eq_abs (min _ _),abs_of_nonneg (by positivity)]
  apply (mul_le_mul (field_le hd t v x) (min_le_right _ _) (by positivity)
    (by unfold inverseSquare; positivity)).trans
  unfold inverseSquare
  by_cases h : x = t • d
  · simpa [h] using sq_nonneg (v (t • d))
  exact le_of_eq (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))))

private theorem near_bound (hd : ‖d‖ = 1) (v : Space → ℝ) (t : ℝ) (x : Space) :
    ‖nearPart d v t x‖ ≤ (ball (0 : Space) 1).indicator
      (fun y => v (y+t • d)^2 / ‖y‖^2) x := by
  simp only [nearPart,farPart,add_sub_cancel_right,← mul_one_sub]
  by_cases hx : x ∈ ball (0 : Space) 1
  · rw [indicator_of_mem hx,norm_mul,Real.norm_eq_abs (1-_),abs_of_nonneg
      (sub_nonneg.mpr (min_le_left _ _))]
    apply (mul_le_of_le_one_right (norm_nonneg _) (by simp)).trans
    simpa only [inverseSquare,add_sub_cancel_right] using field_le hd t v (x+t • d)
  have hn : 1 ≤ ‖x‖ := by simpa [mem_ball] using hx
  rw [min_eq_left (by nlinarith : (1:ℝ) ≤ ‖x‖^2),sub_self,mul_zero,norm_zero,
    indicator_of_notMem hx]

theorem field_continuous (hv : Slice v) (hd : ‖d‖ = 1) :
    Continuous (fun r => field d r v) := by
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv.reg x).cont
  have hf (t) : Integrable (farPart d v t) := by
    apply hv.mass.mono' _ (Eventually.of_forall (far_bound hd v t))
    exact (show Measurable (farPart d v t) by unfold farPart fieldDensity; fun_prop).aestronglyMeasurable
  have hn (t) : Integrable (nearPart d v t) :=
    ((field_int hv hd t).sub' (hf t)).comp_add_right (t • d)
  have he (t : ℝ) : field d t v = (∫ x, farPart d v t x) + (∫ x, nearPart d v t x) := by
    rw [show (∫ x, nearPart d v t x) = _ from
      integral_add_right_eq_self (fun x => fieldDensity d t v x - farPart d v t x) (t • d),
      integral_sub (field_int hv hd t) (hf t)]
    unfold field
    ring
  simp_rw [he]
  apply Continuous.add
  · apply continuous_iff_continuousAt.mpr
    intro r
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun t =>
      (hf t).aestronglyMeasurable) (Eventually.of_forall fun t =>
        Eventually.of_forall (far_bound hd v t)) hv.mass ?_
    filter_upwards [show ∀ᵐ x : Space, x ≠ r • d from by simp [ae_iff]] with x hx
    have hnz := pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    exact (show ContinuousAt (fun t => farPart d v t x) r by
      unfold farPart fieldDensity
      fun_prop (disch := assumption)).tendsto
  apply continuous_iff_continuousAt.mpr
  intro r
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (r • d) 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) (hc.pow 2).continuousOn
  let B := fun x : Space => v z^2 / ‖x‖^2
  have hi : IntegrableOn B (ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C := v z^2) (α := 2)
      (by simp [Space]) (by norm_num [Space]) _ (show Measurable B by unfold B; fun_prop).aestronglyMeasurable
    filter_upwards with x
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two,← div_eq_mul_inv,Real.norm_eq_abs,
      abs_of_nonneg (by unfold B; positivity)]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun t =>
    (hn t).aestronglyMeasurable) ?_ (hi.integrable_indicator measurableSet_ball) ?_
  · filter_upwards [ball_mem_nhds r (by norm_num : (0:ℝ) < 1)] with t ht
    filter_upwards with x
    apply (near_bound hd v t x).trans
    by_cases hx : x ∈ ball (0 : Space) 1
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply hz
      rw [mem_closedBall,dist_eq_norm,add_sub_assoc,← sub_smul]
      have he := norm_add_le x ((t-r) • d)
      rw [norm_smul,hd,mul_one,Real.norm_eq_abs] at he
      rw [mem_ball,dist_zero_right] at hx
      rw [mem_ball,Real.dist_eq] at ht
      linarith
    rw [indicator_of_notMem hx,indicator_of_notMem hx]
  filter_upwards with x
  simp only [nearPart,farPart,fieldDensity,add_sub_cancel_right]
  exact (show Continuous (fun t => v (x+t • d)^2 * inner ℝ x d / ‖x‖^3 -
    v (x+t • d)^2 * inner ℝ x d / ‖x‖^3 * min 1 (‖x‖^2)) by fun_prop).continuousAt

theorem totalField_continuous {n : ℕ} {s : Fin (n+1) → Bool} {u : Wave (n+1)}
    (hu : Trial s u) (hd : ‖d‖ = 1) : Continuous (totalField u d) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply tendsto_finsetSum
  intro i _
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun t =>
    (electron_field hu hd t i).1.aestronglyMeasurable) ?_ ((hu.kfinite i).const_mul 4) ?_
  · exact Eventually.of_forall fun t => (hu.regular i).mono fun y hy => norm_field hy hd t
  exact (hu.regular i).mono fun y hy => (field_continuous hy hd).continuousAt

theorem Water.response_continuous {u : Wave 10} (x : Space) (hu : Trial Water.spin u) :
    Continuous (fun r => Water.response (Water.stretchOH x r) u) :=
  ((continuous_id.pow 2).neg.mul (totalField_continuous hu (Water.dir_norm x))).sub continuous_const

end ShapeAnalysis.Schrodinger
