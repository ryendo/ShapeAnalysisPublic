import ShapeAnalysis.Schrodinger.WaterForceCertificate

/-! Quantitative sufficient conditions, with the arithmetic checked
independently of the still required electronic estimates. -/
noncomputable section
open Intval2Lean Matrix Filter Set
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water.Realization

/-- Rational LDL test at a fixed accuracy budget. -/
def forceBudget : ForceMatrix (1/10000) 320 42 (1/1000) (1/10^11) (1/50000) (4*10^12) where
  boxes := Quadratic.box2 (1/12500) (-360) (4000000000-42-1/50000)
  factor := !![1,-4500000;0,1]
  pivots := ![1/12500,0]
  check := by decide +kernel
  encl := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Quadratic.box2,Box.Holds]
  pos := by norm_num
  penalty := by norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : Space} {P : Realization x E} {σ b : ℝ}

/-- The constants here are sufficient tolerances. This theorem does
not assert that the ten-electron problem meets them. -/
theorem short_bond_test (hx : x ∈ shapes) (hR : x 1 ≤ 2)
    (hk : P.KineticBound 8) (hm : ∀ᶠ r in 𝓝 (x 1), P.Carries (stretchOH x r))
    (v : State) (hv : ‖P.embed v‖ < 10) {n : ℕ}
    (C : P.Complement (P.embed v) (energy (system x) v.val) (1/1000) n)
    (hr : ‖P.residual (P.embed v) (energy (system x) v.val)‖ ≤ 1/10^11)
    (hs : |σ| ≤ 1) (hb : b ∈ Icc 0 1)
    (hg : 1/10000 < σ*(response x v.val-b)) : ForceSide x b σ := by
  have ht := pow_le_pow_left₀ hx.2.1.le hR 2
  refine certify_force hx hk hm v C hr hs hg ?_ ?_ forceBudget
  · linarith only [hv,mul_le_mul_of_nonneg_right ht (norm_nonneg (P.embed v))]
  rw [abs_of_nonneg (by linarith [hb.1] : 0 ≤ 8+b)]
  linarith [hb.2]

end ShapeAnalysis.Schrodinger.Water.Realization
