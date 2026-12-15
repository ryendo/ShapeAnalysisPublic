import ShapeAnalysis.Analysis.Poisson

/-! Transfer lemmas for variational inequalities. The geometric rearrangement
and any quantitative improvement must be proved for the domains in use. -/
open SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} (Ω D : EuclideanDomain d)

/-- A norm-preserving energy decrease gives a Faber–Krahn comparison.
A lower bound on the improvement for normalized ground states transfers
with the same constant. -/
theorem faber_krahn_transfer (δ : ℝ)
    (rearrange : ∀ u : zeroGraph Ω, GroundState Ω u →
      ∃ v : zeroGraph D, ‖valueZero D v‖ = 1 ∧
        ‖gradZero D v‖^2 + δ ≤ ‖gradZero Ω u‖^2) :
    level D 1 + δ ≤ level Ω 1 := by
  obtain ⟨u,hu,_⟩ := exists_oriented Ω 0
  obtain ⟨v,hv,h⟩ := rearrange u hu
  exact ((add_le_add (level_one_le v hv) le_rfl).trans h).trans_eq hu.energy

/-- A version that takes weak energy improvement on all test functions. -/
theorem faber_krahn_of_polya_szego
    (rearrange : ∀ u : zeroGraph Ω, ∃ v : zeroGraph D,
      ‖valueZero D v‖ = ‖valueZero Ω u‖ ∧ ‖gradZero D v‖ ≤ ‖gradZero Ω u‖) :
    level D 1 ≤ level Ω 1 := by
  simpa using faber_krahn_transfer Ω D 0 (fun u hu => by
    obtain ⟨v,hv,h⟩ := rearrange u
    exact ⟨v,hv.trans hu.unit,by rw [add_zero]; exact pow_le_pow_left₀ (norm_nonneg _) h 2⟩)

/-- The exact torsion deficit makes it enough to rearrange the torsion
function. Both the gain in the integral and the energy saving are retained. -/
theorem saint_venant_transfer (a b : ℝ) (v : zeroGraph D)
    (hm : torsion Ω + a ≤ inner ℝ (unitLoad D) (valueZero D v))
    (hg : ‖gradZero D v‖^2 + b ≤ ‖gradZero Ω (torsionFunction Ω)‖^2) :
    torsion Ω + 2*a + b ≤ torsion D := by
  linarith [torsion_deficit D v, torsion_energy Ω,
    sq_nonneg ‖gradZero D (torsionFunction D - v)‖]

end ShapeAnalysis.SpecGeo
