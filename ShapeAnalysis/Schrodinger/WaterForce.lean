import ShapeAnalysis.Schrodinger.CoulombForce
import ShapeAnalysis.Schrodinger.WaterSeparation

/-! Stretch the second OH bond while retaining both the first length
and the angle. Differentiate only at fixed electronic trial states. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

def stretchOH (x : Space) (r : ℝ) : Space := !₂[x 0,r,x 2]
def direction (x : Space) : Space := !₂[cos (x 2*π/180),sin (x 2*π/180),0]
def angleCos (x : Space) := cos (x 2*π/180)

theorem dir_norm (x : Space) : ‖direction x‖ = 1 := by
  have he : ‖direction x‖^2 = 1 := by
    simp [direction,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs]
  nlinarith [norm_nonneg (direction x)]

theorem stretch_pos (x : Space) (r : ℝ) : (system (stretchOH x r)).pos 2 = r • direction x := by
  ext i
  fin_cases i <;> simp [system,stretchOH,direction]

theorem stretch_self (x : Space) : stretchOH x (x 1) = x := by
  ext i
  fin_cases i <;> rfl

theorem stretch_twice (x : Space) (r t : ℝ) : stretchOH (stretchOH x r) t = stretchOH x t := rfl

variable {x : Space} {u : Wave 10}

theorem stretch_near (hx : x ∈ shapes) : ∀ᶠ r in 𝓝 (x 1), stretchOH x r ∈ shapes := by
  have hd : ∀ᶠ r in 𝓝 (x 1), x 2 = 0 → x 0 ≠ r := by
    by_cases h : x 2 = 0
    · filter_upwards [eventually_ne_nhds (hx.2.2.2 h).symm] with r hr using fun _ => hr.symm
    · simp [h]
  filter_upwards [hd,lt_mem_nhds hx.2.1] with r hr hp using ⟨hx.1,hp,hx.2.2.1,hr⟩

/-- Inward electronic force on H₂ times the squared second length,
with the oxygen nuclear contribution subtracted. -/
def response (x : Space) (u : Wave 10) :=
  -(x 1)^2 * totalField u (direction x) (x 1) - 8

/-- Radial component of the H–H repulsion in the same scaling. -/
def push (x : Space) := (x 1)^2 * (x 1 - x 0 * angleCos x) / (hh x)^3

private def fixedBody (x : Space) (v : Space → ℝ) :=
  (∫ z, kin v z)/2 - (8*(∫ z, attraction 0 v z) + (∫ z, attraction ((system x).pos 1) v z))

private theorem electronic (x : Space) (r : ℝ) (hu : Trial spin u) :
    (∑ i, ∫ y, oneBody (system (stretchOH x r)) (slice u i y)) =
      (∑ i, ∫ y, fixedBody x (slice u i y)) - totalPotential u (direction x) r := by
  unfold totalPotential
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Integrable (fun y => fixedBody x (slice u i y)) :=
    ((hu.kfinite i).div_const 2).sub (((hu.pfinite i 0).const_mul 8).add (hu.pfinite i _))
  rw [← integral_sub hi (hu.pfinite i _)]
  apply integral_congr_ae
  filter_upwards with y
  unfold oneBody fixedBody
  rw [Fin.sum_univ_three,stretch_pos]
  change _ - (8 * _ + 1 * _ + 1 * _) = _
  rw [one_mul,one_mul,← sub_sub]
  rfl

theorem repulsion_deriv (hx : x ∈ shapes) :
    HasDerivAt (fun r => (system (stretchOH x r)).repulsion)
      (-(8 + push x)/(x 1)^2) (x 1) := by
  let p := (system x).pos 1
  have he : (system x).pos 2 = x 1 • direction x := by
    simpa only [stretch_self] using stretch_pos x (x 1)
  have hn : p ≠ x 1 • direction x := by
    rw [← he]
    exact (distinct hx).ne (by decide : (1:Fin 3) ≠ 2)
  have hf := coulomb_deriv (fun _ => 1) hn
  have h1 := hx.2.1
  have h8 := (hasDerivAt_const (x 1) (8:ℝ)).div (hasDerivAt_id' (x 1)) h1.ne'
  have hd := (h8.const_add (8/x 0)).add hf
  have hdot : inner ℝ (p-x 1 • direction x) (direction x) = x 0 * angleCos x - x 1 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,dir_norm,one_pow,mul_one]
    simp [p,system,direction,angleCos,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
  have hh' : ‖p-x 1 • direction x‖ = hh x := by rw [← he]; rfl
  have ha : -(8+push x)/(x 1)^2 =
      (0*x 1-8*1)/(x 1)^2 + fieldDensity (direction x) (x 1) (fun _ => 1) p := by
    rw [fieldDensity,hdot,hh',push]
    have hp := hh_pos hx
    field_simp
    ring
  rw [ha]
  apply hd.congr_of_eventuallyEq
  filter_upwards [stretch_near hx] with r hr
  rw [nuclear_cost hr,hh,stretch_pos]
  simp only [Pi.div_apply,attraction,one_pow]
  rfl

/-- Full Born–Oppenheimer variation at a fixed ten-electron trial.
The derivative of the optimized electronic infimum is not assumed. -/
theorem energy_deriv (hx : x ∈ shapes) (hu : Trial spin u) :
    HasDerivAt (fun r => energy (system (stretchOH x r)) u)
      ((response x u - push x)/(x 1)^2) (x 1) := by
  have hd := (((total_field hu (dir_norm x) (x 1)).const_sub
    (∑ i, ∫ y, fixedBody x (slice u i y))).add_const (∫ z, pairDensity u z)).add
      (repulsion_deriv hx)
  have he : (response x u - push x)/(x 1)^2 =
      -totalField u (direction x) (x 1) + -(8+push x)/(x 1)^2 := by
    have hp := hx.2.1
    unfold response
    field_simp
    ring
  rw [he]
  apply hd.congr_of_eventuallyEq
  filter_upwards with r
  rw [energy,electronic x r hu]
  rfl

theorem balance (hx : x ∈ shapes) (hm : IsMinOn value shapes x)
    (hu : Trial spin u) (he : energy (system x) u = value x) :
    response x u = push x := by
  have h : IsLocalMin (fun r => energy (system (stretchOH x r)) u) (x 1) := by
    filter_upwards [stretch_near hx] with r hr
    rw [stretch_self,he]
    exact (show value x ≤ value (stretchOH x r) from hm hr).trans (BO.upper _ (value_spec hr) hu)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp
    (h.hasDerivAt_eq_zero (energy_deriv hx hu))).resolve_right (pow_ne_zero _ hx.2.1.ne'))

end ShapeAnalysis.Schrodinger.Water
