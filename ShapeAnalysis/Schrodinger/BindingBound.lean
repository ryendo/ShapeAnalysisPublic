import ShapeAnalysis.Schrodinger.Quadratic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Rational matrix certificates for the global lower envelope. -/
noncomputable section
namespace ShapeAnalysis.Schrodinger.Prolate

def lower (r : ℝ) := (-r^3-4*r^2-2*r+2) / (2*r*(r+1)^2)

theorem lower_uniform {r : ℝ} (hr : 0 < r) : -(723/1000) ≤ lower r := by
  have h₁ := Quadratic.gram 446 (-837) 1571 (by decide +kernel) r
  have h₂ := Quadratic.gram 566 (-(2125/2)) 2000 (by decide +kernel) r
  norm_num at h₁ h₂
  unfold lower
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hr.le h₁,h₂]

/-- Outside this interval the lower envelope strictly exceeds the trial energy. -/
theorem distance_test {r : ℝ} (hr : 0 < r) (he : lower r ≤ -(189/326)) :
    89/100 < r ∧ r < 11 := by
  unfold lower at he
  rw [div_le_iff₀ (by positivity)] at he
  constructor
  · by_contra! h
    have h0 := sub_nonneg.mpr h
    linarith [mul_nonneg h0 hr.le, mul_nonneg h0 (sub_nonneg.mpr (pow_le_pow_left₀ hr.le h 2))]
  · by_contra! h
    have h1 : 0 ≤ r-11 := by linarith
    linarith [sq_nonneg (r-11), mul_nonneg h1 (sq_nonneg (r-11))]

end ShapeAnalysis.Schrodinger.Prolate
