import ShapeAnalysis.Certificates.FanCertificate
import ShapeAnalysis.Numerics.FEM.CellSpectrum
import ShapeAnalysis.Certificates.FluxCorrection

/-! Concrete checks of the separate data, flux and eigenvalue claims. -/
open ShapeAnalysis ShapeAnalysis.FEM SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.Tests
open Reference

/-- All three loads are free. The constant concerns this reconstruction. -/
theorem fan_optimal (K : ℝ) :
    (∀ z, ‖Fan.defect z‖^2 ≤ K * ‖frame.load center z‖^2) ↔ 1/6 ≤ K := by
  refine ⟨Fan.sharp, fun h z => ?_⟩
  exact (Fan.correction z).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem four_refinements (w : zeroGraph domain) :
    ∃ z : Fin 256 → ℝ, ‖valueZero _ w - (frame.grid 4).load z‖^2 ≤
      (9/128) * ‖gradZero _ w‖^2 := by
  have h := refined_data 4 w
  rw [show (18:ℝ)/4^4 = 9/128 by norm_num] at h
  exact h

theorem high_index : 512/9 ≤ Triangle.eigenvalue frame.triangle 1025 := by
  rw [show (512:ℝ)/9 = 4^5/18 by norm_num]
  exact spectral_tail 5 (by decide)

/-- Correction does not increase the squared defect in any load direction. -/
theorem two_directions {n : ℕ} {P : Verified.Pencil n} (V : Verified.Conforming domain P)
    (d : ℕ) (z : Fin (4^d) → ℝ) :
    ‖(corrected V d).defect z‖^2 ≤ ‖(gridReconstruction V d).defect z‖^2 :=
  (gridReconstruction V d).no_worse _ (horizontal.difference vertical _) z

/-- For the second quartic Ritz value only the corrected matrix bound is left. -/
theorem corrected_second (d : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hg : (K • (frame.grid d).mass - (corrected Quartic.conforming.some d).gram).PosSemidef) :
    Triangle.eigenvalue frame.triangle 2 ∈ Set.Icc ((40/3) / (1+(40/3)*(18/4^d+K))) (40/3) := by
  have h : Triangle.eigenvalue frame.triangle 2 ∈
      Set.Icc (((40/3:ℚ):ℝ) / (1+((40/3:ℚ):ℝ)*(18/4^d+K))) ((40/3:ℚ):ℝ) :=
    corrected_enclosure Quartic.conforming.some d hK hg 1 ⟨40/3,40/3⟩ (by norm_num)
      (Quartic.counts 1).1.le (Quartic.counts 1).2.le
  norm_num at h
  exact h

end ShapeAnalysis.Tests

#intval2lean_check ShapeAnalysis.FEM.Frame.load_cell
#intval2lean_check ShapeAnalysis.FEM.Frame.load_norm_sq
#intval2lean_check ShapeAnalysis.FEM.Frame.balance
#intval2lean_check ShapeAnalysis.FEM.Frame.conforming_with_shape
#intval2lean_check ShapeAnalysis.FEM.Reference.Fan.orthogonal
#intval2lean_check ShapeAnalysis.FEM.Reference.Fan.load_gram
#intval2lean_check ShapeAnalysis.FEM.Reference.Fan.defect_gram
#intval2lean_check ShapeAnalysis.FEM.Reference.Fan.psd
#intval2lean_check ShapeAnalysis.FEM.Reference.Fan.sharp
#intval2lean_check ShapeAnalysis.FEM.Reference.Fan.residual
#intval2lean_check ShapeAnalysis.FEM.Reference.Fan.enclosure
#intval2lean_check ShapeAnalysis.FEM.Cell.mean_error
#intval2lean_check ShapeAnalysis.FEM.Cells.data
#intval2lean_check ShapeAnalysis.FEM.Cells.load_mass
#intval2lean_check ShapeAnalysis.FEM.Cells.mass_pos
#intval2lean_check ShapeAnalysis.FEM.Frame.quarter_cover
#intval2lean_check ShapeAnalysis.FEM.Frame.quarter_disjoint
#intval2lean_check ShapeAnalysis.FEM.Frame.leaf_measure
#intval2lean_check ShapeAnalysis.FEM.Frame.leaf_length
#intval2lean_check ShapeAnalysis.FEM.Reference.refined_data
#intval2lean_check ShapeAnalysis.FEM.Reference.spectral_tail
#intval2lean_check ShapeAnalysis.FEM.Sweep.flux_balance
#intval2lean_check ShapeAnalysis.Verified.Conforming.solve_orthogonal
#intval2lean_check ShapeAnalysis.Verified.Conforming.Reconstruction.gram_eq
#intval2lean_check ShapeAnalysis.FEM.Reference.refined_enclosure
#intval2lean_check ShapeAnalysis.FEM.Reference.quartic_enclosure
#intval2lean_check ShapeAnalysis.Verified.Conforming.Reconstruction.least
#intval2lean_check ShapeAnalysis.FEM.Reference.corrected_enclosure
#intval2lean_check ShapeAnalysis.Tests.fan_optimal
#intval2lean_check ShapeAnalysis.Tests.four_refinements
#intval2lean_check ShapeAnalysis.Tests.high_index
#intval2lean_check ShapeAnalysis.Tests.two_directions
#intval2lean_check ShapeAnalysis.Tests.corrected_second
