import ShapeAnalysis.Spectrum.SpecGeo
import ShapeAnalysis.Certificates.Intval2Lean

/-! From certified pencil enclosures to a bound for a family of domains.
The two variational estimates below are obligations of the discretization. -/
namespace ShapeAnalysis.Verified
open SpectralGeometry Intval2Lean

variable {X : Type*} {d n : ℕ}

/-- Finite matrix positions start at zero. Dirichlet levels start at one. -/
def ordinal (i : Fin n) : SpectralIndex := ⟨i.val + 1, Nat.succ_pos _⟩

/-- The upper comparison needs one continuum trial space. The lower comparison
must find a large quotient in each continuum trial space. -/
theorem dirichlet_enclosure {S : Set X} (Ω : X → EuclideanDomain d)
    (P : X → Pencil n) (i : Fin n) (s : Box) (lower upper : ℝ → ℝ)
    (hl : MonotoneOn lower (Set.Icc (s.lo : ℝ) (s.hi : ℝ)))
    (hu : MonotoneOn upper (Set.Icc (s.lo : ℝ) (s.hi : ℝ)))
    (ranked : ∀ x ∈ S, Indexed.RankedEigenvalue (P x).A (P x).B i s)
    (below : ∀ x ∈ S, ∀ v, OrderedRoots (P x) v →
      ∀ L : AdmissibleVariationalSubspace (SpecGeo.problem (Ω x)) (ordinal i),
        ∃ w : L.carrier, w ≠ 0 ∧
          lower (v i) ≤ variationalRayleighQuotient (SpecGeo.problem (Ω x)) w)
    (above : ∀ x ∈ S, ∀ v, OrderedRoots (P x) v →
      ∃ L : AdmissibleVariationalSubspace (SpecGeo.problem (Ω x)) (ordinal i),
        ∀ w : L.carrier, w ≠ 0 →
          variationalRayleighQuotient (SpecGeo.problem (Ω x)) w ≤ upper (v i)) :
    EnclosesOn S (fun x => SpecGeo.level (Ω x) (ordinal i)) (lower s.lo) (upper s.hi) := by
  refine enclose_of_ranked P i s lower upper hl hu ranked ?_
  intro x hx v hv
  obtain ⟨L, hL⟩ := above x hx v hv
  exact ⟨SpecGeo.lower_of_trials (Ω x) (below x hx v hv),
    SpecGeo.upper_of_trial (Ω x) L hL⟩

end ShapeAnalysis.Verified

#intval2lean_check ShapeAnalysis.SpecGeo.level_spec
#intval2lean_check ShapeAnalysis.SpecGeo.level_pos
#intval2lean_check ShapeAnalysis.SpecGeo.level_mono
#intval2lean_check ShapeAnalysis.Verified.dirichlet_enclosure
