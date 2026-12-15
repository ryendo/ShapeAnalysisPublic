import ShapeAnalysis.Schrodinger.Trial
import Mathlib.Analysis.InnerProductSpace.Dual

/-! An explicitly integrable, compactly supported three-dimensional orbital.
The quartic cutoff gives a continuous derivative on the boundary. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace ShapeAnalysis.Schrodinger.CompactOrbital

private def ramp (x : ℝ) := (max 0 x)^2

private theorem slope (x : ℝ) : HasDerivAt ramp (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_left h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [ramp,max_eq_left hy.le]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ => max 0 t) (𝓝[≠] 0) (𝓝 (2 * max (0:ℝ) 0)) := by
      simpa using (show Continuous (fun t : ℝ => max 0 t) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
    apply ht.congr
    intro t
    simp only [ramp,max_self,zero_add,smul_eq_mul]
    rcases le_or_gt t 0 with h|h
    · simp [max_eq_left h]
    · rw [max_eq_right h.le]
      field_simp
      ring
  · rw [max_eq_right h.le]
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [ramp,max_eq_right hy.le]

def bump (R : ℝ) (a x : Space) := ramp (R^2-‖x-a‖^2)

theorem at_center {R : ℝ} (hR : 0 < R) (a : Space) : bump R a a ≠ 0 := by
  simp [bump,ramp,max_eq_right (sq_nonneg R),hR.ne']

theorem smooth (R : ℝ) (a : Space) : ContDiff ℝ 1 (bump R a) := by
  have hc : ContDiff ℝ 1 ramp := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (slope x).differentiableAt,?_⟩
    rw [show deriv ramp = fun x => 2 * max 0 x from funext fun x => (slope x).deriv]
    fun_prop
  exact hc.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))

theorem inside {R : ℝ} {a x : Space} (hR : 0 < R) (hx : bump R a x ≠ 0) :
    ‖x-a‖ < R := by
  by_contra! h
  have ht := pow_le_pow_left₀ hR.le h 2
  exact hx (by simp [bump,ramp,max_eq_left (sub_nonpos.mpr ht)])

private theorem gradient (c R : ℝ) (a x : Space) :
    kin (fun z => c * bump R a z) x =
      16*c^2*‖x-a‖^2 * (max 0 (R^2-‖x-a‖^2))^2 := by
  have hf : HasFDerivAt (fun z => R^2-‖z-a‖^2) (-(2 • innerSL ℝ (x-a))) x := by
    simpa using (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq.const_sub (R^2))
  have hd := ((slope _).comp_hasFDerivAt x hf).const_mul c
  change ‖fderiv ℝ (fun z => c * (ramp ∘ fun y => R^2-‖y-a‖^2) z) x‖^2 = _
  rw [hd.fderiv,← Nat.cast_smul_eq_nsmul ℝ 2]
  simp only [norm_smul,norm_neg,innerSL_apply_norm,Real.norm_eq_abs,mul_pow,sq_abs]
  norm_num
  ring

private theorem cutoff {R : ℝ} (hR : 0 < R) (f g : ℝ → ℝ)
    (hi : ∀ r ∈ Ioc 0 R, f r = g r) (ho : ∀ r > R, f r = 0) :
    (∫ r in Ioi (0:ℝ), f r) = ∫ r in (0:ℝ)..R, g r := by
  have hs : Ioc (0:ℝ) R ⊆ Ioi 0 := fun _ h => h.1
  have he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r ∉ Ioc 0 R → f r = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact fun h => ho r (lt_of_not_ge fun hl => h ⟨hr,hl⟩)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero he,
    Measure.restrict_restrict_of_subset hs,intervalIntegral.integral_of_le hR.le]
  exact setIntegral_congr_fun measurableSet_Ioc hi


private theorem mass_poly (R : ℝ) :
    (∫ r in (0:ℝ)..R, r^2*(R^2-r^2)^4) = 128/3465*R^11 := by
  let p := fun r : ℝ => R^8*(r^3/3) - 4*R^6*(r^5/5) + 6*R^4*(r^7/7) -
    4*R^2*(r^9/9) + r^11/11
  have hd (r : ℝ) : HasDerivAt p (r^2*(R^2-r^2)^4) r := by
    have h := hasDerivAt_id' r
    have he := ((((((h.pow 3).div_const 3).const_mul (R^8)).sub
      (((h.pow 5).div_const 5).const_mul (4*R^6))).add
      (((h.pow 7).div_const 7).const_mul (6*R^4))).sub
      (((h.pow 9).div_const 9).const_mul (4*R^2))).add ((h.pow 11).div_const 11)
    convert! he using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p
  ring

private theorem kin_poly (R : ℝ) :
    (∫ r in (0:ℝ)..R, r^4*(R^2-r^2)^2) = 8/315*R^9 := by
  let p := fun r : ℝ => R^4*(r^5/5) - 2*R^2*(r^7/7) + r^9/9
  have hd (r : ℝ) : HasDerivAt p (r^4*(R^2-r^2)^2) r := by
    have h := hasDerivAt_id' r
    have he := ((((h.pow 5).div_const 5).const_mul (R^4)).sub
      (((h.pow 7).div_const 7).const_mul (2*R^2))).add ((h.pow 9).div_const 9)
    convert! he using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p
  ring

private theorem attr_poly (R : ℝ) :
    (∫ r in (0:ℝ)..R, r*(R^2-r^2)^4) = R^10/10 := by
  let p := fun r : ℝ => (R^2-r^2)^5/(-10)
  have hd (r : ℝ) : HasDerivAt p (r*(R^2-r^2)^4) r := by
    have he := ((((hasDerivAt_id' r).pow 2).const_sub (R^2)).pow 5).div_const (-10)
    convert! he using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p
  ring


private theorem ball_integral {R : ℝ} (hR : 0 < R) (a : Space)
    {f : Space → ℝ} (hi : Integrable f) (g : ℝ → ℝ)
    (h : ∀ x, 0 < ‖x-a‖ → ‖x-a‖ ≤ R → ‖x-a‖^2*f x = g ‖x-a‖)
    (h0 : ∀ x, R < ‖x-a‖ → f x = 0) :
    (∫ x, f x) = (volume : Measure Space).toSphere.real univ * ∫ r in (0:ℝ)..R, g r := by
  rw [polar a f hi]
  have he (w : Direction) :
      (∫ r in Ioi (0:ℝ), r^2 * f (r • (w : Space) + a)) = ∫ r in (0:ℝ)..R, g r := by
    have hd (r : ℝ) (hr : 0 < r) : ‖r • (w : Space) + a - a‖ = r := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    apply cutoff hR
    · intro r hr
      have hh := h (r • (w : Space) + a)
      rw [hd r hr.1] at hh
      exact hh hr.1 hr.2
    · intro r hr
      rw [h0 _ (by rw [hd r (hR.trans hr)]; exact hr),mul_zero]
  simp_rw [he]
  rw [integral_const,smul_eq_mul]

/-- Both ratios hold for arbitrary amplitudes, including zero. -/
theorem ratios {R : ℝ} (hR : 0 < R) {a : Space} {c : ℝ}
    {v : Space → ℝ} (hv : Slice v) (he : ∀ x, v x = c * bump R a x) :
    (∫ x, kin v x) = 11/R^2 * (∫ x, v x^2) ∧
    (∫ x, attraction a v x) = 693/(256*R) * (∫ x, v x^2) := by
  have hh (x : Space) (hx : ‖x-a‖ ≤ R) : max 0 (R^2-‖x-a‖^2) = R^2-‖x-a‖^2 :=
    max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2))
  have hz (x : Space) (hx : R < ‖x-a‖) : max 0 (R^2-‖x-a‖^2) = 0 :=
    max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hR.le hx.le 2))
  have h0 (x) (hx : R < ‖x-a‖) : v x = 0 := by simp [he,bump,ramp,hz x hx]
  have hm := ball_integral hR a hv.mass (fun r => c^2*(r^2*(R^2-r^2)^4))
    (fun x _ hx => by rw [he,bump,ramp,hh x hx]; ring) (fun x hx => by rw [h0 x hx]; norm_num)
  have hk := ball_integral hR a hv.kinetic (fun r => 16*c^2*(r^4*(R^2-r^2)^2))
    (fun x _ hx => by rw [show v = _ from funext he,gradient,hh x hx]; ring)
    (fun x hx => by rw [show v = _ from funext he,gradient,hz x hx]; ring)
  have ha := ball_integral hR a (hv.potential a) (fun r => c^2*(r*(R^2-r^2)^4))
    (fun x hp hx => by rw [attraction,he,bump,ramp,hh x hx]; field_simp)
    (fun x hx => by simp [attraction,h0 x hx])
  rw [intervalIntegral.integral_const_mul,mass_poly] at hm
  rw [intervalIntegral.integral_const_mul,kin_poly] at hk
  rw [intervalIntegral.integral_const_mul,attr_poly] at ha
  rw [hm,hk,ha]
  constructor <;> field_simp <;> ring

end ShapeAnalysis.Schrodinger.CompactOrbital
