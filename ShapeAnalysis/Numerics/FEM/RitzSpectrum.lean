import ShapeAnalysis.Certificates.PencilSpectrum
import ShapeAnalysis.Numerics.FEM.Projection

/-! Exact min–max and reciprocal estimates for ordered Ritz values. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix
namespace ShapeAnalysis.Verified
variable {d n : ℕ} {Ω : EuclideanDomain d} {P : Pencil n}

namespace Pencil
variable (P : Pencil n)

def quotient (x : Fin n → ℝ) := (x ⬝ᵥ P.A.mulVec x) / (x ⬝ᵥ P.B.mulVec x)

private theorem mass_pos {x} (hx : x ≠ 0) : 0 < x ⬝ᵥ P.B.mulVec x := by
  simpa only [star_trivial] using P.mass.dotProduct_mulVec_pos hx

def trialBounds (i : Fin n) : Set ℝ :=
  {t | ∃ f : (Fin (i.val + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ), Function.Injective f ∧
    ∀ x, x ≠ 0 → P.quotient (f x) ≤ t}

/-- The minimum is attained by an injective trial map. Every competing
map admits a nonzero parameter with at least this Rayleigh quotient. -/
theorem minmax (i : Fin n) : IsLeast (P.trialBounds i) (P.values i) := by
  constructor
  · have h := (P.upper_iff i _).mpr le_rfl
    obtain ⟨f,hf,ha⟩ := trial_of_inertia (k := i.val+1) (P.values i • P.B - P.A) (by omega)
    refine ⟨f,hf,fun x hx => ?_⟩
    have he := ha x
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      sub_nonneg] at he
    exact (div_le_iff₀ (P.mass_pos ((map_ne_zero_iff _ hf).mpr hx))).mpr he
  · rintro t ⟨f,hf,ha⟩
    have h := (P.lower_iff i _).mpr le_rfl
    obtain ⟨x,hx,he⟩ := witness_of_inertia (P.A - P.values i • P.B)
      (by rw [Module.finrank_pi,Fintype.card_fin]; omega) f
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      sub_nonneg] at he
    exact ((le_div_iff₀ (P.mass_pos ((map_ne_zero_iff _ hf).mpr hx))).mpr he).trans (ha x hx)

theorem ordered_minmax {v} (hv : OrderedRoots P v) (i : Fin n) :
    IsLeast (P.trialBounds i) (v i) := (hv.unique P.ordered).symm ▸ P.minmax i

end Pencil

namespace Conforming
variable (V : Conforming Ω P)
include V

theorem level_le_ritz (i : Fin n) :
    SpecGeo.level Ω (ordinal i) ≤ P.values i :=
  V.upper i _ ((P.upper_iff i _).mpr le_rfl)

theorem ritz_pos (i : Fin n) : 0 < P.values i :=
  (SpecGeo.level_pos Ω (ordinal i)).trans_le (V.level_le_ritz i)

/-- A single projection estimate controls all represented ranks, including
both ends of an eigenvalue cluster. -/
theorem reciprocal_error {C : ℝ} (h : V.ErrorBound C) (i : Fin n) :
    (SpecGeo.level Ω (ordinal i))⁻¹ - (P.values i)⁻¹ ∈ Set.Icc 0 (C^2) := by
  have hp := SpecGeo.level_pos Ω (ordinal i)
  have hq := V.ritz_pos i
  have hb := (V.ritz h).lower i hq.le ((P.lower_iff i _).mpr le_rfl)
  constructor
  · apply sub_nonneg.mpr
    simpa only [one_div] using one_div_le_one_div_of_le hp (V.level_le_ritz i)
  · rw [div_le_iff₀ (by positivity)] at hb
    field_simp
    nlinarith only [hb]

end Conforming
end ShapeAnalysis.Verified
