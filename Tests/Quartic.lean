import ShapeAnalysis.Applications.RightTriangles.RightSpectrum
import ShapeAnalysis.Certificates.Hypercircle

/-! Regression checks of the ranked, continuum and shape-family statements. -/
open ShapeAnalysis ShapeAnalysis.FEM Intval2Lean
namespace ShapeAnalysis.Tests

open Reference

/-- The off-diagonal entry is needed for the strict bound below the quotient
of the pure cubic. The continuous value is independently enclosed. -/
theorem relative_error {μ : ℝ} (h : (Quartic.boxes 0).Holds μ) :
    Triangle.eigenvalue frame.triangle 1 < μ ∧
    μ < (1+3/40) * Triangle.eigenvalue frame.triangle 1 ∧ μ < 56/9 := by
  have hm := (Box.holds_iff_mem_Icc _ _).mp h
  change ((58898990/10000000 : ℚ) : ℝ) ≤ μ ∧ μ ≤ ((58898991/10000000 : ℚ) : ℝ) at hm
  norm_num at hm
  obtain ⟨hl,hu⟩ := Sine.interval
  exact ⟨by linarith,by linarith,by linarith⟩

theorem middle_endpoint :
    Indexed.RankedEigenvalue Quartic.pencil.A Quartic.pencil.B 1 ⟨40/3,40/3⟩ ∧
      Triangle.eigenvalue frame.triangle 2 ≤ 40/3 := ⟨Quartic.ranked 1, Quartic.second⟩

open RightTriangles

/-- Two disjoint observation sets even if the rank in each cell is unknown. -/
theorem unordered_gap {s t : Scales} (hs : s ∈ cell 1 (6/5)) (ht : t ∈ cell (9/4) 3)
    (i j : Fin 3) :
    Triangle.eigenvalue (shape t) (Verified.ordinal i) + 1/5 ≤
      Triangle.eigenvalue (shape s) (Verified.ordinal j) := by
  have hi : Verified.ordinal i ≤ 3 := by
    change i.val+1 ≤ 3
    omega
  have hj : 1 ≤ Verified.ordinal j := Nat.succ_le_succ (Nat.zero_le _)
  exact (add_le_add_left (SpecGeo.level_mono (Triangle.domain (shape t)) hi) _).trans
    ((cross_gap hs ht).trans (SpecGeo.level_mono (Triangle.domain (shape s)) hj))

/-- Exercise the complete route from the two Gram matrices to the second
continuum level. The mesh data and the PSD witness are inputs. -/
theorem second_from_reconstruction {m : ℕ} {H K : ℝ}
    {V : Verified.Conforming domain Quartic.pencil} (R : V.Reconstruction m H)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (M G : Reals m m)
    (hm : ∀ x, ‖R.load x‖^2 = x ⬝ᵥ M.mulVec x)
    (hg : ∀ x, ‖R.defect x‖^2 = x ⬝ᵥ G.mulVec x)
    (hp : (K • M - G).PosSemidef) :
    Triangle.eigenvalue frame.triangle 2 ∈ Set.Icc ((40/3) / (1+(40/3)*(H+K))) (40/3) := by
  have h : Triangle.eigenvalue frame.triangle 2 ∈
      Set.Icc (((40/3:ℚ):ℝ) / (1+((40/3:ℚ):ℝ)*(H+K))) ((40/3:ℚ):ℝ) :=
    R.enclosure hH hK (R.of_psd M G hm hg hp) 1 ⟨40/3,40/3⟩ (by norm_num)
      (Quartic.counts 1).1.le (Quartic.counts 1).2.le
  norm_num at h
  exact h

end ShapeAnalysis.Tests

#intval2lean_check ShapeAnalysis.FEM.Bubble.realization
#intval2lean_check ShapeAnalysis.FEM.PositiveMode.eigenfunction
#intval2lean_check ShapeAnalysis.FEM.PositiveMode.first
#intval2lean_check ShapeAnalysis.FEM.Reference.moment
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.assembly
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.conforming
#intval2lean_check ShapeAnalysis.Verified.block_inertia
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.counts
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.ranked
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.first
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.second
#intval2lean_check ShapeAnalysis.FEM.Reference.Quartic.third
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.exact_first
#intval2lean_check ShapeAnalysis.FEM.Reference.Sine.interval
#intval2lean_check ShapeAnalysis.Verified.Conforming.Reconstruction.of_psd
#intval2lean_check ShapeAnalysis.Verified.Conforming.Reconstruction.mesh_error
#intval2lean_check ShapeAnalysis.Verified.Conforming.Reconstruction.enclosure
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.indexed
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.cross_gap
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.sine_lower
#intval2lean_check ShapeAnalysis.FEM.RightTriangles.minimizer_scales
#intval2lean_check ShapeAnalysis.Tests.relative_error
#intval2lean_check ShapeAnalysis.Tests.middle_endpoint
#intval2lean_check ShapeAnalysis.Tests.unordered_gap
#intval2lean_check ShapeAnalysis.Tests.second_from_reconstruction
