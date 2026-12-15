import ShapeAnalysis
import SpectralGeometry

/-! Adapter for the canonical Sobolev realization in SpecGeo. -/
namespace ShapeAnalysis.SpecGeo
open SpectralGeometry

variable {d : ℕ} (Ω : EuclideanDomain d)

/-- The canonical Dirichlet problem. No global choice of Sobolev instance. -/
noncomputable abbrev problem :=
  @dirichletVariationalProblem d Ω (Sobolev.realization Ω)

theorem valid (k : SpectralIndex) : IsValidVariationalIndex (problem Ω) k :=
  @Dirichlet.valid d Ω (Sobolev.realization Ω) k

/-- A real-valued observation is available because every positive index is valid. -/
noncomputable def level (k : SpectralIndex) : ℝ :=
  variationalEigenvalueAt (problem Ω) ⟨k, valid Ω k⟩

theorem level_spec (k : SpectralIndex) :
    @Dirichlet.eigenvalue d Ω (Sobolev.realization Ω) k = some (level Ω k) := by
  change variationalEigenvalue (problem Ω) k = _
  rw [variationalEigenvalue, dif_pos (valid Ω k)]
  rfl

theorem level_pos (k : SpectralIndex) : 0 < level Ω k := by
  obtain ⟨r, hr, hp, _⟩ := Dirichlet.all_levels Ω k
  have he : level Ω k = r := Option.some.inj ((level_spec Ω k).symm.trans hr)
  exact he.symm ▸ hp

theorem level_mono : Monotone (level Ω) := by
  intro i j hij
  exact variationalEigenvalueAt_mono (problem Ω) ⟨i, valid Ω i⟩ ⟨j, valid Ω j⟩ hij

/-- One admissible trial space suffices for an upper bound. -/
theorem upper_of_trial {k : SpectralIndex} {u : ℝ}
    (L : AdmissibleVariationalSubspace (problem Ω) k)
    (h : ∀ x : L.carrier, x ≠ 0 →
      variationalRayleighQuotient (problem Ω) x ≤ u) : level Ω k ≤ u := by
  refine (csInf_le (valid Ω k).bddBelow ⟨L, rfl⟩).trans (csSup_le L.rayleigh_nonempty ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- A lower comparison must control every admissible trial space. -/
theorem lower_of_trials {k : SpectralIndex} {l : ℝ}
    (h : ∀ L : AdmissibleVariationalSubspace (problem Ω) k,
      ∃ x : L.carrier, x ≠ 0 ∧
        l ≤ variationalRayleighQuotient (problem Ω) x) : l ≤ level Ω k := by
  apply le_csInf (valid Ω k).nonempty
  rintro _ ⟨L, rfl⟩
  obtain ⟨x, hx, hl⟩ := h L
  exact hl.trans (le_csSup L.rayleigh_bddAbove ⟨x, hx, rfl⟩)

end ShapeAnalysis.SpecGeo
