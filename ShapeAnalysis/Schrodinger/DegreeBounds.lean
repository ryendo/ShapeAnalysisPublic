import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on the cosine of an angle given in degrees. -/
noncomputable section
open Real
namespace ShapeAnalysis.Schrodinger

/-- Evaluate the sine on a third of the angle offset. The degree-five
remainder on this smaller interval suffices to separate the endpoints. -/
theorem cos_degrees_box {l u t : ℝ}
    (hl : l ≤ (t-90)*π/540) (hu : (t-90)*π/540 ≤ u)
    (hl' : 0 ≤ l) (hu' : u ≤ 1) (hp : 0 ≤ l-u^3/6) :
    let a := l-u^3/6
    let b := u-l^3/6+u^5/100;
    -(3*b-4*a^3) ≤ cos (t*π/180) ∧ cos (t*π/180) ≤ -(3*a-4*b^3) := by
  let x := (t-90)*π/540
  have h0 : 0 ≤ x := hl'.trans hl
  have h1 : |x| ≤ 1 := by rw [abs_of_nonneg h0]; exact hu.trans hu'
  have e := (abs_le.mp (sin_bound h1)).2
  rw [abs_of_nonneg h0] at e
  have bl : l-u^3/6 ≤ sin x := by
    linarith only [show l ≤ x from hl,sin_ge_sub_cube h0,
      pow_le_pow_left₀ h0 (show x ≤ u from hu) 3]
  have bu : sin x ≤ u-l^3/6+u^5/100 := by
    linarith only [e, show x ≤ u from hu,pow_le_pow_left₀ hl' (show l ≤ x from hl) 3,
      pow_le_pow_left₀ h0 (show x ≤ u from hu) 5]
  rw [show t*π/180 = 3*x + π/2 by unfold x; ring,cos_add_pi_div_two,sin_three_mul]
  dsimp only
  constructor <;> linarith only [bl,bu,pow_le_pow_left₀ hp bl 3,pow_le_pow_left₀ (hp.trans bl) bu 3]

end ShapeAnalysis.Schrodinger
