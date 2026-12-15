import ShapeAnalysis.Certificates.AffineTriangle
import ShapeAnalysis.Inverse.P1Accuracy
import Intval2Lean.Audit

namespace ShapeAnalysis.Accuracy
open FEM FEM.Lattice
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := ![0,3/2,1/4]
  y := ![0,0,2]
  valid := by decide +kernel

def D : ℚ := 89/16
def t : ℚ := 37629983058725923375401/5000000000000000000000
def tolerance : ℚ := 1/1000000

theorem edges : ∀ i j, T.lengthSq i j ≤ D := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem eigenvalue_error :
    (T.frame.p1Pencil (enumerate 20)).values ⟨1, by decide +kernel⟩ -
      Triangle.eigenvalue T.frame.triangle 2 ∈ Set.Icc 0 (tolerance : ℝ) := by
  have hu := T.affine_box 2 10 t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h := T.absolute_rate (enumerate_full 20) edges ⟨1, by decide +kernel⟩
    (B := T.affineHi 10 t) hu.2 (by decide +kernel)
  refine ⟨h.1,h.2.trans ?_⟩
  exact_mod_cast (show T.rateCost 20 D 1 * (T.affineHi 10 t)^2 /
    (1 - T.rateCost 20 D 1 * T.affineHi 10 t) ≤ tolerance by decide +kernel)

theorem ratios_error :
    dist (Triangle.p1Ratios T.frame.triangle 18) (Triangle.ratios T.frame.triangle) ≤
      (tolerance : ℝ) := by
  have hl := T.affine_box 1 5 t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hu := T.affine_box 3 13 t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h := T.ratios_error 18 edges (a := T.affineLo 5 t) (B := T.affineHi 13 t)
    (by decide +kernel) hl.1 hu.2 (by decide +kernel)
  refine h.trans ?_
  exact_mod_cast (show T.ratioRadius 18 D (T.affineLo 5 t) (T.affineHi 13 t) ≤ tolerance
    by decide +kernel)

#intval2lean_check eigenvalue_error
#intval2lean_check ratios_error
end ShapeAnalysis.Accuracy
