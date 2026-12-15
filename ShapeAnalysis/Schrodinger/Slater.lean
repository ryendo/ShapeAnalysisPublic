import ShapeAnalysis.Schrodinger.Prolate
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Analytic evaluation of a trial function on the entire half-strip. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Prolate

def trial (s : Plane) := Real.exp (-(4/3)*s.1)

private def mon (i j : ℕ) (s : Plane) : ℝ :=
  (s.1^i * Real.exp (-(8/3)*s.1)) * s.2^j

private theorem mon_int (i j : ℕ) : Integrable (mon i j) μ := by
  have hi : IntegrableOn (fun x : ℝ => x^i * Real.exp (-(8/3)*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1:ℝ) < (i : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) i]) (by norm_num : (0:ℝ) < 1)
      (by norm_num : (0:ℝ) < 8/3)
  have hj : IntegrableOn (fun y : ℝ => y^j) (Ioc (-1) 1) :=
    (show Continuous (fun y : ℝ => y^j) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hi.mul_prod hj

private theorem mon_value (i j : ℕ) :
    (∫ s, mon i j s ∂μ) =
      (3/8:ℝ)^(i+1) * i.factorial * ((1-(-1:ℝ)^(j+1))/(j+1)) := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0:ℝ) < (i:ℝ)+1 by positivity) (show (0:ℝ) < 8/3 by norm_num)
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast] at he
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, ← neg_mul] at he
  unfold mon μ
  rw [integral_prod_mul (fun x : ℝ => x^i * Real.exp (-(8/3)*x)) (fun y : ℝ => y^j),
    he, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_pow]
  norm_num

private theorem trial_sq (s : Plane) : trial s ^ 2 = Real.exp (-(8/3)*s.1) := by
  rw [trial,sq,← Real.exp_add]
  ring_nf

private theorem trial_dx (s : Plane) : dx trial s = -(4/3) * trial s := by
  simp [dx,trial,mul_comm]

private theorem trial_dy (s : Plane) : dy trial s = 0 := by simp [dy,trial]

private theorem trial_mass :
    mass trial = mon 2 0 + (fun s => 2 * mon 1 0 s) + mon 0 0 - mon 0 2 := by
  funext s
  simp only [mass, X, Y, trial_sq, Pi.add_apply, Pi.sub_apply, mon]
  ring

private theorem trial_kinetic :
    kinetic trial = fun s => (16/9) * (mon 2 0 + fun t => 2 * mon 1 0 t) s := by
  funext s
  simp only [kinetic, X, Y, trial_dx, trial_dy, mul_pow, trial_sq, Pi.add_apply, mon]
  ring

private theorem trial_potential : potential trial = mon 1 0 + mon 0 0 := by
  funext s
  simp only [potential, trial_sq, Pi.add_apply, mon]
  ring

private theorem trial_fx :
    fx trial = (fun s => 2 * potential trial s) - fun s => (3/2) * kinetic trial s := by
  funext s
  simp only [fx, kinetic, trial_dx, trial_dy, Pi.sub_apply]
  ring

private theorem trial_fy : fy trial = mon 0 0 - fun s => 3 * mon 0 2 s := by
  funext s
  simp only [fy, trial_dy, Pi.sub_apply, trial_sq, mon]
  ring

theorem trial_values : M trial = 163/128 ∧ K trial = 11/8 ∧ A trial = 33/32 := by
  unfold M K A
  have h := (mon_int 2 0).add ((mon_int 1 0).const_mul 2)
  rw [trial_mass, trial_kinetic, trial_potential,
    integral_sub' (h.add (mon_int 0 0)) (mon_int 0 2),
    integral_add' h (mon_int 0 0), integral_const_mul, integral_add' (mon_int 1 0) (mon_int 0 0)]
  rw [integral_add' (mon_int 2 0) ((mon_int 1 0).const_mul 2), integral_const_mul]
  norm_num [mon_value,Nat.factorial]

theorem trial_domain : Domain trial := by
  have hk : Integrable (kinetic trial) μ := by
    rw [trial_kinetic]
    exact ((mon_int 2 0).add ((mon_int 1 0).const_mul 2)).const_mul _
  have ha : Integrable (potential trial) μ := by
    rw [trial_potential]
    exact (mon_int 1 0).add (mon_int 0 0)
  refine ⟨?_, ?_, ?_, ?_, hk, ha, ?_, ?_, ?_⟩
  · intro y; unfold trial; fun_prop
  · intro x; unfold trial; fun_prop
  · intro y
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (8/3) (by norm_num)
    have hs := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (8/3) (by norm_num)
    simpa [X,trial_sq,add_mul,mul_assoc] using ht.add (hs.const_mul 2)
  · rw [trial_mass]
    exact (((mon_int 2 0).add ((mon_int 1 0).const_mul 2)).add (mon_int 0 0)).sub (mon_int 0 2)
  · rw [trial_fx]
    exact (ha.const_mul _).sub (hk.const_mul _)
  · rw [trial_fy]
    exact (mon_int 0 0).sub ((mon_int 0 2).const_mul _)
  · rw [trial_values.1]; norm_num

end ShapeAnalysis.Schrodinger.Prolate
