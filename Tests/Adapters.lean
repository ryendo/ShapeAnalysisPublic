import ShapeAnalysis.Inverse.Inverse
import ShapeAnalysis.Numerics.FEM.Projection
import ShapeAnalysis.Variation.Variation

open ShapeAnalysis SpectralGeometry Intval2Lean

namespace ShapeAnalysis.Tests

/-- At a repeated endpoint both inertia tests see a zero matrix.
The upper trial space must retain the full nullspace. -/
theorem repeated_endpoint :
    ∃ f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), Function.Injective f ∧
      ∀ x, 0 ≤ f x ⬝ᵥ ((1 : Reals 2 2) - 1).mulVec (f x) := by
  apply Verified.trial_of_inertia
  have h := Indexed.neg_diagonal (fun _ : Fin 2 => (0 : ℝ))
  simp at h
  simp [h]

/-- The same certified matrix endpoints enclose the ordered finite root and the
physical eigenvalue, with a correction only on the continuum lower endpoint. -/
theorem two_enclosures {d n : ℕ} {Ω : EuclideanDomain d} {P : Verified.Pencil n}
    (V : Verified.Conforming Ω P) {C : ℝ} (hC : V.ErrorBound C)
    (i : Fin n) (s : Box) (hl : 0 ≤ (s.lo : ℝ))
    (hlo : Indexed.negIndex (P.A - (s.lo : ℝ) • P.B) ≤ i.val)
    (hup : Indexed.negIndex ((s.hi : ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    Indexed.RankedEigenvalue P.A P.B i s ∧
      SpecGeo.level Ω (Verified.ordinal i) ∈
        Set.Icc ((s.lo : ℝ) / (1 + (s.lo : ℝ) * C ^ 2)) (s.hi : ℝ) :=
  ⟨Indexed.ranked_of_inertia P.symmetric P.mass i s hlo hup,
    V.enclosure hC i s hl hlo hup⟩

/-- Scaling by two divides every level by four, independently of labeling. -/
theorem double (T : Triangle) (σ : Equiv.Perm (Fin 3)) (k : SpectralIndex) :
    Triangle.eigenvalue (Triangle.scale (T.reindex σ) 2 (by norm_num)) k =
      Triangle.eigenvalue T k / 4 := by
  rw [Triangle.eigenvalue_scale, Triangle.eigenvalue_reindex]
  norm_num

end ShapeAnalysis.Tests

#intval2lean_check ShapeAnalysis.SpecGeo.level_affine_le
#intval2lean_check ShapeAnalysis.SpecGeo.level_antitone
#intval2lean_check ShapeAnalysis.SpecGeo.level_similarity
#intval2lean_check ShapeAnalysis.Triangle.eigenvalue_invariant
#intval2lean_check ShapeAnalysis.Triangle.minimize_area_mul
#intval2lean_check ShapeAnalysis.Triangle.recover_scale
#intval2lean_check ShapeAnalysis.Triangle.firstThree_iff_ratios
#intval2lean_check ShapeAnalysis.Triangle.minimize_on_scales
#intval2lean_check ShapeAnalysis.Triangle.dilation_derivative
#intval2lean_check ShapeAnalysis.Triangle.affine_enclosure_on
#intval2lean_check ShapeAnalysis.Verified.Conforming.enclosure
#intval2lean_check ShapeAnalysis.SpecGeo.groundState_error
#intval2lean_check ShapeAnalysis.eigenbranch_hasDerivAt
#intval2lean_check ShapeAnalysis.SpecGeo.derivative_error
#intval2lean_check ShapeAnalysis.Tests.repeated_endpoint
#intval2lean_check ShapeAnalysis.Tests.two_enclosures
#intval2lean_check ShapeAnalysis.Tests.double
