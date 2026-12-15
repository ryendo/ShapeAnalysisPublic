import ShapeAnalysis.Schrodinger.WaterSeparation
import Mathlib.Analysis.Real.Pi.Bounds

/-! Quantitative angular exclusion on the interacting ten-electron
surface. There is no fitted potential, spectral gap or length equality
hypothesis. The lengths and the angle can all change in the comparison. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water
variable {x : Space}

/-- A necessary force inequality obtained by comparing energies.
The conclusion remains valid without differentiating the electronic infimum. -/
theorem hh_force (hx : x ∈ shapes) (hm : IsMinOn value shapes x) :
    1 ≤ 8 * (-optimum) * (hh x)^2 := by
  have hd := hh_pos hx
  have hv := (optimal_iff hx).mp hm
  have hc : Continuous (fun t : ℝ => 8*(-optimum)*hh x*(hh x+t) + 8*t) := by fun_prop
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ 8*(-optimum)*hh x*(hh x+t) + 8*t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with t ht ht'
    have ht0 := mem_Ioi.mp ht
    obtain ⟨z,hz,he⟩ := hh_competitor hx ht0 (by linarith only [ht'])
    have hle := (hm hz).trans he
    rw [hv] at hle
    have hp : 0 < hh x+t := by positivity
    field_simp at hle
    apply le_of_mul_le_mul_left _ ht0
    linarith only [hle]
  have hh' := ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto h
  linarith only [hh']

/-- A uniform improvement, including for shapes with quite different OH lengths. -/
theorem hh_improvement (hx : x ∈ shapes) (hd : hh x ≤ 1/50) :
    ∃ z ∈ shapes, value z + 1/30 < value x := by
  have hd0 := hh_pos hx
  have h0 : 0 < 8/x 0 := div_pos (by norm_num) hx.1
  have h1 : 0 < 8/x 1 := div_pos (by norm_num) hx.2.1
  have hp := screened_lower hx
  rw [nuclear_cost hx] at hp
  have h2 := one_div_le_one_div_of_le hd0 hd
  have hv : 50 - 44065/128 ≤ value x := by linarith only [h0,h1,h2,hp]
  obtain ⟨z,hz,he⟩ := hh_competitor hx (t := 1/2000) (by norm_num) (by norm_num)
  have hh : 50 - 1/(1/50+1/2000) ≤ 1/hh x - 1/(hh x+1/2000) := by
    have hq : 0 < hh x + 1/2000 := by positivity
    field_simp
    nlinarith only [hd,mul_le_mul_of_nonneg_left hd hd0.le]
  exact ⟨z,hz,by linarith only [he,hv,hh]⟩

/-- Angle and two independent OH lengths at every global minimizer. -/
theorem angular_obstruction (hx : x ∈ shapes) (hm : IsMinOn value shapes x) :
    1/2500 < (x 0 - x 1)^2 + 4*x 0*x 1 * sin (bondAngle x*π/360)^2 ∧
    1 ≤ 8*(-optimum)*((x 0 - x 1)^2 + 4*x 0*x 1 * sin (bondAngle x*π/360)^2) := by
  rw [bondAngle_eq hx,← hh_sq]
  refine ⟨?_,hh_force hx hm⟩
  have hd : 1/50 < hh x := by
    by_contra! h
    obtain ⟨z,hz,he⟩ := hh_improvement hx h
    exact he.not_ge (le_trans (show value x ≤ value z from hm hz) (le_add_of_nonneg_right (by norm_num)))
  nlinarith only [hd,sq_nonneg (hh x - 1/50)]

/-- An entire region of the three-dimensional optimization has a positive
energy gap above the global infimum, even if no minimizer exists. -/
theorem small_angle_gap (hx : x ∈ shapes) (hr : x 0 ≤ 2) (hs : x 1 ≤ 2)
    (he : |x 0 - x 1| ≤ 9/1000) (ha : bondAngle x ≤ 1/2) :
    optimum + 1/30 < value x := by
  rw [bondAngle_eq hx] at ha
  let t := x 2 * π / 360
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hx.2.2.1.1 pi_pos.le) (by norm_num)
  have hu : t ≤ 11/2520 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right ha pi_pos.le,pi_lt_d6]
  have hsin : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_gt_d6])
  have hb := pow_le_pow_left₀ hsin ((sin_le ht).trans hu) 2
  have hl := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hl
  have hp : 4*x 0*x 1 ≤ 16 := by
    linarith only [mul_le_mul hr hs hx.2.1.le (by norm_num)]
  have hd : hh x ≤ 1/50 := by
    have hj := mul_le_mul hp hb (sq_nonneg _) (by norm_num)
    have h : hh x^2 ≤ (1/50:ℝ)^2 := by
      rw [hh_sq]
      unfold t at hj
      linarith only [hj,hl]
    nlinarith only [h,sq_nonneg (hh x - 1/50)]
  obtain ⟨z,hz,hz'⟩ := hh_improvement hx hd
  linarith only [optimum_le hz,hz']

end ShapeAnalysis.Schrodinger.Water
