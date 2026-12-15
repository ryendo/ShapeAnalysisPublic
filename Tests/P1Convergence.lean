import ShapeAnalysis.Inverse.P1Accuracy
import ShapeAnalysis.Certificates.AffineTriangle
import ShapeAnalysis.Applications.ReferenceTriangle.P1Reference
import Intval2Lean.Audit

/-! Repeated determinant roots, an exact Ritz endpoint and the geometry factor. -/
noncomputable section
open Intval2Lean Matrix ShapeAnalysis.Verified ShapeAnalysis.FEM
namespace ShapeAnalysis.Tests.P1Convergence

def repeated : Pencil 2 where
  A := 1
  B := 1
  symmetric := isHermitian_one
  mass := PosDef.one

theorem repeated_endpoint (i : Fin 2) : repeated.values i = 1 := by
  have hr : OrderedRoots repeated (fun _ => 1) := by
    refine ⟨monotone_const,fun t => ?_⟩
    simp [repeated,det_fin_two,sq]
  exact congrFun (repeated.ordered.unique hr) i

example (i : Fin 2) : IsLeast (repeated.trialBounds i) 1 := by
  rw [← repeated_endpoint i]
  exact repeated.minmax i

example (i : Fin 2) :
    Indexed.negIndex (repeated.A - (1:ℝ) • repeated.B) ≤ i.val ∧
    Indexed.negIndex ((1:ℝ) • repeated.B - repeated.A) ≤ 2 - 1 - i.val :=
  ⟨(repeated.lower_iff i _).mpr (repeated_endpoint i).ge,
    (repeated.upper_iff i _).mpr (repeated_endpoint i).le⟩

open ShapeAnalysis.FEM.Reference.P1

theorem exact_second : pencil.values 1 = 256 / 15 := by
  have h := (pencil.ranked_iff 1 _).mp (ranked 1)
  have hb := (Box.holds_iff_mem_Icc _ _).mp h
  norm_num [boxes] at hb
  exact hb

open ShapeAnalysis.FEM.Lattice

theorem diameter_sq : ∀ j k, T.lengthSq j k ≤ 18 := by
  intro j k
  fin_cases j <;> fin_cases k <;> decide +kernel

theorem second_interval :
    Triangle.eigenvalue T.frame.triangle 2 ∈ Set.Icc ((256 / 6927 : ℚ) : ℝ) ((256 / 15 : ℚ) : ℝ) := by
  have h := T.certified_rate (E := E) (enumerate_full 2) diameter_sq 1 (boxes 1)
    (by decide +kernel) (ranked 1)
  rw [show T.rateLower 2 18 (boxes 1).lo = 256 / 6927 by decide +kernel] at h
  exact h

-- No matrix at either of these depths is assembled in the test.
theorem inverse_eight :
    ‖Conforming.inverseDirichlet T.frame.dom - (T.frame.p1 (enumerate 8)).discreteInverse‖ ≤
      ((27 / 4096 : ℚ) : ℝ) := by
  rw [← show T.rateCost 8 18 1 = 27 / 4096 by decide +kernel]
  exact T.inverse_rate (enumerate_full 8) diameter_sq

theorem second_twelve :
    (T.frame.p1Pencil (enumerate 12)).values ⟨1,by decide⟩ -
      Triangle.eigenvalue T.frame.triangle 2 ∈ Set.Icc 0 ((3267 / 1048279 : ℚ) : ℝ) := by
  have h := T.affine_box 2 10 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hu : Triangle.eigenvalue T.frame.triangle 2 ≤ ((11 : ℚ) : ℝ) := by
    exact h.2.trans (by exact_mod_cast (show T.affineHi 10 0 ≤ 11 by decide +kernel))
  have he := T.absolute_rate (enumerate_full 12) diameter_sq ⟨1,by decide⟩
    (B := 11) hu (by decide +kernel)
  rw [show T.rateCost 12 18 1 * 11^2 / (1 - T.rateCost 12 18 1 * 11) = 3267 / 1048279
    by decide +kernel] at he
  exact he

theorem ratios_twelve :
    dist (Triangle.p1Ratios T.frame.triangle 10) (Triangle.ratios T.frame.triangle) ≤
      ((1215 / 1048171 : ℚ) : ℝ) := by
  have hl := T.affine_box 1 5 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hu := T.affine_box 3 13 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [← show T.ratioRadius 10 18 5 15 = 1215 / 1048171 by decide +kernel]
  exact T.ratios_error 10 diameter_sq (by decide +kernel)
    (hl.1.trans' (by exact_mod_cast (show 5 ≤ T.affineLo 5 0 by decide +kernel)))
    (hu.2.trans (by exact_mod_cast (show T.affineHi 13 0 ≤ 15 by decide +kernel)))
    (by decide +kernel)

example : T.rateCost 8 18 1 = 27 / 4096 := by decide +kernel
example : T.rateCost 9 18 1 = 27 / 16384 := by decide +kernel

end ShapeAnalysis.Tests.P1Convergence

open ShapeAnalysis
#intval2lean_check Verified.OrderedRoots.unique
#intval2lean_check Verified.Pencil.ranked_iff
#intval2lean_check Verified.Pencil.minmax
#intval2lean_check Verified.Conforming.reciprocal_error
#intval2lean_check Verified.Conforming.galerkin_unique
#intval2lean_check Verified.Conforming.error_iff_opNorm
#intval2lean_check FEM.Cell.vertex_estimate
#intval2lean_check FEM.Frame.interpolation_sq
#intval2lean_check FEM.Frame.p1_error_eventually
#intval2lean_check FEM.Frame.inverse_tendsto
#intval2lean_check FEM.Frame.reciprocal_eventually
#intval2lean_check FEM.Frame.enumerated_value_tendsto
#intval2lean_check FEM.Frame.reciprocal_rate
#intval2lean_check FEM.RatTriangle.rate_enclosure
#intval2lean_check FEM.Reference.divergence_zero
#intval2lean_check FEM.Reference.hdet_zero
#intval2lean_check FEM.Reference.Form.dense
#intval2lean_check FEM.Reference.Chart.transport_dense
#intval2lean_check FEM.Frame.regularLoads_dense
#intval2lean_check FEM.Frame.p1_projection_rate
#intval2lean_check FEM.Frame.p1_inverse_rate
#intval2lean_check FEM.Frame.p1_reciprocal_rate
#intval2lean_check FEM.Frame.p1_absolute_rate
#intval2lean_check FEM.RatTriangle.inverse_rate
#intval2lean_check FEM.RatTriangle.absolute_rate
#intval2lean_check FEM.RatTriangle.certified_rate
#intval2lean_check FEM.Frame.triangle_frame
#intval2lean_check Triangle.p1Ratios_error
#intval2lean_check Triangle.ratios_ne_of_p1_gap
#intval2lean_check Triangle.noisy_recovery_at
#intval2lean_check FEM.RatTriangle.ratios_error
#intval2lean_check Tests.P1Convergence.ratios_twelve
#intval2lean_check Tests.P1Convergence.inverse_eight
#intval2lean_check Tests.P1Convergence.second_interval
#intval2lean_check Tests.P1Convergence.second_twelve
#intval2lean_check Tests.P1Convergence.exact_second
#intval2lean_check Tests.P1Convergence.repeated_endpoint
