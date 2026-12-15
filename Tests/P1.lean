import ShapeAnalysis.Applications.ReferenceTriangle.P1Reference
/-! The two proofs below require no external matrix bounds. -/
namespace ShapeAnalysis.Tests
open ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference

theorem corrected_second_default (d : ℕ) :
    Triangle.eigenvalue frame.triangle 2 ∈ Set.Icc ((40/3) / (1+(40/3)*(18/4^d+9))) (40/3) :=
  by
    have h := corrected_enclosure Quartic.conforming.some d (by norm_num : (0:ℝ) ≤ 9)
      (corrected_psd _ _) 1 (Quartic.boxes 1) (by norm_num [Quartic.boxes])
      (Quartic.counts 1).1.le (Quartic.counts 1).2.le
    norm_num [Quartic.boxes,Verified.ordinal] at h ⊢
    exact h

theorem second_p1 :
    Triangle.eigenvalue frame.triangle 2 ∈ Set.Icc (256/1455) (256/15) := by
  have h := P1.enclosure 1 2
  change Triangle.eigenvalue frame.triangle 2 ∈ Set.Icc
    (((256/15:ℚ):ℝ) / (1 + ((256/15:ℚ):ℝ) * (18/4^2 + 9/2))) ((256/15:ℚ):ℝ) at h
  norm_num at h ⊢
  exact h

end ShapeAnalysis.Tests
#intval2lean_check ShapeAnalysis.FEM.Lattice.nodes_card
#intval2lean_check ShapeAnalysis.FEM.Lattice.enumerate_full
#intval2lean_check ShapeAnalysis.FEM.RatTriangle.node
#intval2lean_check ShapeAnalysis.FEM.RatTriangle.reconstruct
#intval2lean_check ShapeAnalysis.FEM.Roof.realization
#intval2lean_check ShapeAnalysis.FEM.Frame.leaf_area
#intval2lean_check ShapeAnalysis.FEM.Frame.weight_product
#intval2lean_check ShapeAnalysis.FEM.Frame.realize_hat
#intval2lean_check ShapeAnalysis.FEM.Frame.nodal
#intval2lean_check ShapeAnalysis.FEM.Frame.restrict_hat
#intval2lean_check ShapeAnalysis.FEM.Frame.restrict_grad
#intval2lean_check ShapeAnalysis.FEM.Frame.basis_mass
#intval2lean_check ShapeAnalysis.FEM.Frame.basis_stiff
#intval2lean_check ShapeAnalysis.FEM.Frame.p1_independent
#intval2lean_check ShapeAnalysis.FEM.Frame.stiffness_pos
#intval2lean_check ShapeAnalysis.FEM.Frame.p1
#intval2lean_check ShapeAnalysis.FEM.Sweep.as_integral
#intval2lean_check ShapeAnalysis.FEM.Sweep.flux_bound
#intval2lean_check ShapeAnalysis.FEM.Sweep.default_psd
#intval2lean_check ShapeAnalysis.FEM.Sweep.corrected_psd
#intval2lean_check ShapeAnalysis.FEM.Reference.corrected_psd
#intval2lean_check ShapeAnalysis.FEM.Frame.p1_enclosure
#intval2lean_check ShapeAnalysis.FEM.RatTriangle.inner_eq
#intval2lean_check ShapeAnalysis.FEM.RatTriangle.stiffness_eq
#intval2lean_check ShapeAnalysis.FEM.RatTriangle.mass_eq
#intval2lean_check ShapeAnalysis.FEM.RatTriangle.lower_index
#intval2lean_check ShapeAnalysis.FEM.RatTriangle.upper_index
#intval2lean_check ShapeAnalysis.FEM.Reference.P1.stiffness_table
#intval2lean_check ShapeAnalysis.FEM.Reference.P1.mass_table
#intval2lean_check ShapeAnalysis.FEM.Reference.P1.counts
#intval2lean_check ShapeAnalysis.FEM.Reference.P1.ranked
#intval2lean_check ShapeAnalysis.FEM.Reference.P1.enclosure
