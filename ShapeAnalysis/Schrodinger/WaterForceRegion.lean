import ShapeAnalysis.Schrodinger.WaterForceForms
import ShapeAnalysis.Schrodinger.WaterForceAngles

/-! Restrictions on the location of *any* global minimizer, obtained
from the virial estimate and electron screening. No form realization
or spectral isolation is assumed. -/
noncomputable section
open Real Filter Set ShapeAnalysis.Schrodinger.Dilation
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

variable {x : Space}

theorem response_bound (hx : x ∈ shapes) (u : State) :
    |response x u.val + 8| ≤ (x 1)^2 * (8*T u.val) := by
  have hp := hx.2.1
  rw [mul_comm,← div_le_iff₀ (sq_pos_of_pos hp),← abs_of_pos (sq_pos_of_pos hp),← abs_div]
  apply le_of_tendsto (electronic_part_deriv hx u).tendsto_slope_zero.abs
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hv : 0 < |h| := abs_pos.mpr hh
  simp only [smul_eq_mul,abs_mul,abs_inv]
  rw [inv_mul_le_iff₀ hv]
  have he := electronic_part_move x u (x 1+h) (x 1)
  rwa [add_sub_cancel_left] at he

private theorem trial_kinetic {u : Wave 10} (hx : x ∈ shapes)
    (hu : Trial spin u) {δ : ℝ} (hd : 0 < δ) (he : energy (system x) u < optimum + δ^2) :
    T u ≤ (sqrt (-optimum)+δ)^2 := by
  have hh : sqrt (T u) ≤ sqrt (-optimum)+δ := by
    by_contra! hn
    have hl : δ ≤ sqrt (T u) - sqrt (-optimum) := by linarith only [hn]
    linarith only [virial_error hx hu,he,pow_le_pow_left₀ hd.le hl 2]
  simpa only [sq_sqrt (T_nonneg u)] using pow_le_pow_left₀ (sqrt_nonneg _) hh 2

/-- A virial force bound with the actual global energy. -/
theorem radial_force (hx : x ∈ shapes) (hm : IsMinOn value shapes x) :
    |push x + 8| ≤ (x 1)^2 * (8*(-optimum)) := by
  by_contra! hn
  let f := fun δ : ℝ => (x 1)^2 * (8*(sqrt (-optimum)+δ)^2)
  have h : f 0 < |push x+8| := by
    simpa [f,sq_sqrt (neg_nonneg.mpr optimum_neg.le)] using hn
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), f δ < |push x+8| :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt (gt_mem_nhds h)
  obtain ⟨δ,hf,hδ⟩ := (ht.and (show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioi 0 from self_mem_nhdsWithin)).exists
  have hd := mem_Ioi.mp hδ
  obtain ⟨a,ha,ha'⟩ := exists_between hf
  have hw : ∀ᶠ r in 𝓝 (x 1), r^2 * (8*(sqrt (-optimum)+δ)^2) < a :=
    (show Continuous (fun r : ℝ => r^2 * (8*(sqrt (-optimum)+δ)^2)) by fun_prop).continuousAt
      (gt_mem_nhds ha)
  have hu : ∀ᶠ p in 𝓝 (push x), a < |p+8| :=
    (show Continuous (fun p : ℝ => |p+8|) by fun_prop).continuousAt (lt_mem_nhds ha')
  obtain ⟨r,hr,u,hv,hy,he,_,hb⟩ := force_limit hx hm hw hu (sq_pos_of_pos hd)
  have hl := response_bound hy ⟨u,hv⟩
  have hi : |response (stretchOH x r) u + 8| ≤ r^2 * (8*(sqrt (-optimum)+δ)^2) :=
    hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (trial_kinetic hx hv hd he) (by norm_num)) (sq_nonneg _))
  exact not_lt_of_ge hi (hr.trans hb)

theorem nuclear_scale {r : ℝ} (hr : 0 < r) (hx : x ∈ shapes) :
    (system (scale r x)).repulsion = (system x).repulsion/r := by
  have hh' : hh (scale r x) = r*hh x := by
    have h : hh (scale r x)^2 = (r*hh x)^2 := by
      rw [hh_sq,mul_pow,hh_sq]
      change (r*x 0-r*x 1)^2 + 4*(r*x 0)*(r*x 1)*sin (x 2*π/360)^2 = _
      ring
    exact (sq_eq_sq₀ (hh_pos (scale_valid hr hx)).le (mul_pos hr (hh_pos hx)).le).mp h
  rw [nuclear_cost (scale_valid hr hx),nuclear_cost hx,hh']
  change 8/(r*x 0) + 8/(r*x 1) + 1/(r*hh x) = _
  simp only [add_div]
  ring

/-- Screen the electrons after scaling the nuclear geometry by a.
Pass to the limit with an approximate electronic ground state. -/
theorem nuclear_envelope (hx : x ∈ shapes) (hm : IsMinOn value shapes x)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a*(system x).repulsion ≤ a^2*(44065/128) + (2*a-1)*optimum := by
  let f := fun δ : ℝ =>
    a^2*(44065/128) + (1-a)*(sqrt (-optimum)+δ)^2 + a*(optimum+δ^2)
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), a*(system x).repulsion ≤ f δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hd := mem_Ioi.mp hδ
    obtain ⟨_,⟨u,hu,rfl⟩,_,he⟩ := (value_spec hx).2.2.exists_between
      (show value x < optimum + δ^2 by
        rw [(optimal_iff hx).mp hm]; exact lt_add_of_pos_right _ (sq_pos_of_pos hd))
    have hl := screened_lower (scale_valid ha hx)
    rw [nuclear_scale ha hx] at hl
    have ht := mul_le_mul_of_nonneg_left (trial_kinetic hx hu hd he) (sub_nonneg.mpr ha')
    have hi := (mul_le_mul_of_nonneg_left hl (sq_nonneg a)).trans
      ((scale_pencil ha hx).1 (show T u + a*W x u ∈ _ from ⟨u,hu,rfl⟩))
    rw [mul_sub,show a^2*((system x).repulsion/a) = a*(system x).repulsion by field_simp] at hi
    unfold W at hi
    unfold f
    linarith only [ht,hi,mul_le_mul_of_nonneg_left he.le ha.le]
  have hh := ge_of_tendsto (show Continuous f by unfold f; fun_prop).continuousWithinAt.tendsto h
  simp only [f,add_zero,sq_sqrt (neg_nonneg.mpr optimum_neg.le)] at hh
  linarith only [hh]

theorem nuclear_cap (hx : x ∈ shapes) (hm : IsMinOn value shapes x) :
    8/x 0 + 8/x 1 + 1/hh x ≤ 44065/256 := by
  rw [← nuclear_cost hx]
  linarith only [nuclear_envelope hx hm (a := 1/2) (by norm_num) (by norm_num)]

/-- At an obtuse or right angle, neither hydrogen can be arbitrarily
close to oxygen. A force inequality and a dilation are used jointly. -/
theorem obtuse_radius (hx : x ∈ shapes) (hm : IsMinOn value shapes x)
    (ha : 90 ≤ bondAngle x) : 0.068 < x 1 := by
  have h0 := hx.1
  have h1 := hx.2.1
  have hc : angleCos x ≤ 0 := by
    rw [bondAngle_eq hx] at ha
    apply cos_nonpos_of_pi_div_two_le_of_le
    · linarith only [mul_le_mul_of_nonneg_right ha pi_pos.le]
    · linarith only [mul_le_mul_of_nonneg_right hx.2.2.1.2 pi_pos.le,pi_pos]
  have hp : 0 ≤ push x := by
    have hh := hh_pos hx
    have ht := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos h0.le hc).trans h1.le)
    unfold push
    positivity
  have hn := nuclear_envelope hx hm (a := 4/5) (by norm_num) (by norm_num)
  rw [nuclear_cost hx] at hn
  have he : 8/x 1 ≤ (4/5)*(44065/128) + (3/4)*optimum := by
    linarith only [hn,div_pos (by norm_num : (0:ℝ)<8) h0,one_div_pos.mpr (hh_pos hx)]
  have hf : 1/(x 1)^2 ≤ -optimum := by
    rw [div_le_iff₀ (sq_pos_of_pos h1)]
    linarith only [hp,(le_abs_self _).trans (radial_force hx hm)]
  by_contra! hb
  have hr := one_div_le_one_div_of_le (sq_pos_of_pos h1) (pow_le_pow_left₀ h1.le hb 2)
  linarith only [he,hf,hr,div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) h1 hb]

end ShapeAnalysis.Schrodinger.Water
