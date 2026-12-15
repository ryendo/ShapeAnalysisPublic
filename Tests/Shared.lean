import ShapeAnalysisAll
import Intval2Lean.Audit

open ShapeAnalysis
#intval2lean_check polyhedron_convergence
#intval2lean_check krawczyk_ball
#intval2lean_check reconstruction_error
#intval2lean_check eigenbranch_second
#intval2lean_check splitting_equation
#intval2lean_check Boundary.bracketing
#intval2lean_check Boundary.robin_mono
#intval2lean_check Boundary.steklov_attained
#intval2lean_check FEM.Cells.dual_lower
#intval2lean_check FEM.RatTriangle.certify
#intval2lean_check Capacity.volume_le
#intval2lean_check mosco_of_resolvent
#intval2lean_check Transmission.solve
#intval2lean_check Transmission.ordered_separation
#intval2lean_check Subdivision.scale_complete
#intval2lean_check FEM.RatTriangle.affine_box
#intval2lean_check FEM.Triangulation.adaptive_data
#intval2lean_check FEM.Frame.cr_affine
#intval2lean_check FEM.Frame.rt_unisolvent
#intval2lean_check FEM.Frame.bernstein_range
#intval2lean_check minimum_of_sublevel
#intval2lean_check MinimizesUpTo.gap
#intval2lean_check Cluster.subspace_error
#intval2lean_check GammaConvergence.minimizers
#intval2lean_check Deformation.homeomorphism
#intval2lean_check SpecGeo.torsion_volume
#intval2lean_check FEM.Cells.lift_error_grid
#intval2lean_check SpecGeo.faber_krahn_of_polya_szego
#intval2lean_check SpecGeo.saint_venant_transfer
#intval2lean_check SpecGeo.nodal_count
#intval2lean_check FEM.Frame.strip_lower
#intval2lean_check SpecGeo.ground_derivative

-- Both leaves meeting at the reconstructed scale must survive.
example : Subdivision.reconstruct 2 ⟨4,4⟩ ⟨1,1⟩ ⟨1,3⟩ =
    [⟨3/2,2⟩, ⟨2,5/2⟩] := by decide +kernel

example : Subdivision.reconstruct 3 ⟨4,4⟩ ⟨6,7⟩ ⟨1,3⟩ = [] := by decide +kernel

#intval2lean_check Triangle.p1Ratios_tendsto
#intval2lean_check Triangle.firstThree_iff_p1_separation
#intval2lean_check Triangle.finite_recovery
#intval2lean_check Triangle.finite_noisy_recovery

#intval2lean_check Cluster.subspace_count
#intval2lean_check Cluster.ldl_count
#intval2lean_check SpecGeo.ranked_of_counts
#intval2lean_check FEM.Reference.Poly.Family.enclose
#intval2lean_check FEM.Frame.vertex_enclosure
#intval2lean_check FEM.RatTriangle.enclose_near
#intval2lean_check Cluster.projection_gap
#intval2lean_check Cluster.window_dimension
#intval2lean_check Cluster.spectral_projection_error
#intval2lean_check Cluster.sharp_residual
#intval2lean_check Cluster.line_projection_error
#intval2lean_check SpecGeo.simple_window
#intval2lean_check FEM.Reference.Poly.Family.certify_line
#intval2lean_check SpecGeo.eigenspace_eq_window
#intval2lean_check SpecGeo.Pullback.transport
#intval2lean_check SpecGeo.IsolatedLevel.energy_bound
#intval2lean_check SpecGeo.IsolatedLevel.affine_expansion
#intval2lean_check SpecGeo.IsolatedLevel.affine_hasFDerivAt
#intval2lean_check SpecGeo.rate_error
#intval2lean_check FEM.Reference.Poly.Gradient.component
#intval2lean_check FEM.Reference.Poly.Family.certify_rates
#intval2lean_check Triangle.Reading.determinant_holds
#intval2lean_check Triangle.Reading.stable
#intval2lean_check strict_of_uniform_remainder
#intval2lean_check Triangle.vary_strict
#intval2lean_check Triangle.localRecovery
#intval2lean_check Triangle.recover_firstThree
#intval2lean_check QuadraticControl.variation
#intval2lean_check QuadraticControl.secant
#intval2lean_check Triangle.vary_enclosure
#intval2lean_check Triangle.chartGap_of_bounds
#intval2lean_check Triangle.ChartGap.control
#intval2lean_check recoveryOn_of_approx
#intval2lean_check RecoveryOn.solve
#intval2lean_check RecoveryOn.noisy
#intval2lean_check Triangle.normalized_recovery
#intval2lean_check Triangle.Reading.inverse_norm
#intval2lean_check Triangle.solve_three
#intval2lean_check Triangle.WindowTest.estimate
#intval2lean_check Triangle.RecoveryTest.checked
#intval2lean_check Triangle.RecoveryTest.three
#intval2lean_check Triangle.stable_three
#intval2lean_check Triangle.RecoveryTest.stability_three
#intval2lean_check Triangle.dist_of_rounded
