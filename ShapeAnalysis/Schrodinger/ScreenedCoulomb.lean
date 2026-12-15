import ShapeAnalysis.Schrodinger.PairIntegral
import ShapeAnalysis.Schrodinger.Quadratic

/-! A one-particle estimate with a rational radial logarithmic derivative.
The matrix certificate is uniform in the radius. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Screening

def charge : ℝ := 145/16
def radius : ℝ := 1/8
theorem radius_pos : 0 < radius := by norm_num [radius]

private def F (r : ℝ) := 6 + (119/160)/(r+7/40)
private def D (r : ℝ) := -(119/160)/(r+7/40)^2

private theorem dF (r : ℝ) (hr : 0 ≤ r) : HasDerivAt F (D r) r := by
  have hd := ((hasDerivAt_const r (119/160 : ℝ)).div ((hasDerivAt_id' r).add_const (7/40))
    (by positivity)).const_add 6
  unfold F D
  simpa only [Pi.div_apply,mul_one,zero_mul,zero_sub] using! hd

/-- After removing the pole, only a quadratic numerator remains. -/
private theorem radial {r : ℝ} (hr : 0 < r) :
    F r ^ 2 - 2*F r/r - D r ≤
      36 - 20/r + 2 * (charge * (r+radius)⁻¹ - 1/4 * r⁻¹) := by
  have h := Quadratic.gram 28672 (-3700) 483 (by decide +kernel) r
  norm_num at h
  unfold F D charge radius
  field_simp
  linarith only [mul_nonneg hr.le h]

private theorem tendsto_F : Tendsto F atTop (𝓝 6) := by
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_atTop_add_const_right atTop (7/40) tendsto_id)
  unfold F
  simpa only [div_eq_mul_inv,Function.comp_def,id_eq,mul_zero,add_zero] using!
    (hi.const_mul (119/160)).const_add 6

variable {c : Space} {v : Space → ℝ}

private def weighted (g : ℝ → ℝ) (r : ℝ) := -(F r * deriv g r + D r * g r)

private theorem weighted_flux (h : RegularAt c v) (w : Direction) :
    IntegrableOn (weighted (flux (ray c v w))) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), weighted (flux (ray c v w)) r) = 0 := by
  let g := flux (ray c v w)
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x = c
    · exact hx.symm ▸ h.cont
    · exact (h.diff x hx).continuousAt
  have hg : Continuous g := by unfold g flux ray; fun_prop
  have hd : IntegrableOn D (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun r hr => dF r hr)
      (fun r _ => div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) tendsto_F
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((h.tail w).eventually
    (Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨C,hC⟩ := isCompact_Icc (a := 0) (b := R) |>.exists_bound_of_continuousOn hg.continuousOn
  have hgi : IntegrableOn (fun r => g r * D r) (Ioi 0) := by
    apply hd.bdd_mul (c := max C 1) hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    rcases le_total r R with hle|hle
    · exact le_max_of_le_left (hC _ ⟨(mem_Ioi.mp hr).le,hle⟩)
    · exact le_max_of_le_right (by simpa [Metric.mem_ball,Real.dist_eq,g] using
        (Metric.mem_ball.mp (hR r hle)).le)
  have hfi : IntegrableOn (fun r => F r * deriv g r) (Ioi 0) := by
    apply (h.integrable w).bdd_mul (c := 41/4)
      (show Measurable F by unfold F; fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have hr' := mem_Ioi.mp hr
    unfold F
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
    linarith
  have hi : IntegrableOn (weighted g) (Ioi 0) := by
    refine (hfi.add hgi).neg.congr (Eventually.of_forall fun r => ?_)
    simp [weighted,mul_comm]
  refine ⟨hi,?_⟩
  have h0 : ContinuousWithinAt (fun r => -(F r * g r)) (Ici 0) 0 :=
    ((dF 0 le_rfl).continuousAt.mul hg.continuousAt).neg.continuousWithinAt
  have hw (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun r => -(F r * g r)) (weighted g r) r := by
    have hn : r • (w : Space) + c ≠ c := by
      simp [(mem_Ioi.mp hr).ne',norm_ne_zero_iff.mp (by simp : ‖(w : Space)‖ ≠ 0)]
    have hv : DifferentiableAt ℝ (ray c v w) r :=
      (h.diff _ hn).comp r (f := fun t : ℝ => t • (w : Space) + c) (by fun_prop)
    have dg : DifferentiableAt ℝ g r := by unfold g flux; fun_prop
    unfold weighted
    rw [add_comm]
    exact ((dF r (mem_Ioi.mp hr).le).mul dg.hasDerivAt).neg
  have ht : Tendsto (fun r => -(F r * g r)) atTop (𝓝 0) := by
    simpa using (tendsto_F.mul (h.tail w)).neg
  simpa [g,flux] using integral_Ioi_of_hasDerivAt_of_tendsto h0 hw hi ht

private theorem weighted_bound (h : RegularAt c v) (w : Direction) {r : ℝ} (hr : 0 < r) :
    weighted (flux (ray c v w)) r ≤
      r^2 * (kin v (r • (w : Space) + c) - 20 * attraction c v (r • (w : Space) + c)
        + 2 * density charge radius c v (r • (w : Space) + c)
        + 36 * v (r • (w : Space) + c)^2) := by
  have hh := ray_bound h w (F r) r hr
  have hx : ‖r • (w : Space) + c - c‖ = r := by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hq := mul_le_mul_of_nonneg_right (radial hr) (sq_nonneg (r * v (r • (w : Space) + c)))
  unfold weighted
  simp only [attraction,hx,density,correction,flux,ray,div_eq_mul_inv] at hh hq ⊢
  linarith only [hh,hq]

/-- One electron with total unscreened charge ten. -/
theorem screened_coulomb (h : Slice v) (c : Space) :
    -18 * (∫ x, v x^2) ≤ (∫ x, kin v x)/2 - 10 * (∫ x, attraction c v x)
      + (∫ x, density charge radius c v x) := by
  let f := fun x => kin v x - 20 * attraction c v x +
    2 * density charge radius c v x + 36 * v x^2
  have hi := h.kinetic.sub' ((h.potential c).const_mul 20)
  have hd := (density_int h radius_pos charge c).const_mul 2
  have hm := h.mass.const_mul 36
  have h0 : 0 ≤ ∫ x, f x := by
    rw [polar c f ((hi.add hd).add hm)]
    apply integral_nonneg
    intro w
    let g := fun r : ℝ => r^2 * f (r • (w : Space) + c)
    change 0 ≤ ∫ r in Ioi (0 : ℝ), g r
    by_cases hg : IntegrableOn g (Ioi 0)
    · obtain ⟨hw,he⟩ := weighted_flux (h.reg c).toRegularAt w
      apply le_trans he.ge
      exact integral_mono_ae hw hg (ae_restrict_of_forall_mem measurableSet_Ioi
        fun _ hr => weighted_bound (h.reg c).toRegularAt w hr)
    · rw [integral_undef hg]
  unfold f at h0
  have hid : Integrable (fun x => kin v x - 20 * attraction c v x + 2 * density charge radius c v x) := hi.add hd
  rw [integral_add hid hm,integral_add hi hd,
    integral_sub h.kinetic ((h.potential c).const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h0
  linarith only [h0]

end ShapeAnalysis.Schrodinger.Screening
