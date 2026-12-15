import ShapeAnalysis.Certificates.Dirichlet
import ShapeAnalysis.Spectrum.Comparison
import ShapeAnalysis.Certificates.Inertia

/-! Conforming Rayleigh–Ritz bounds with a certified projection error. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix
namespace ShapeAnalysis.Verified

variable {d n : ℕ} {Ω : EuclideanDomain d} {P : Pencil n}

/-- Exact assembly identities in the actual Dirichlet space. -/
structure Conforming (Ω : EuclideanDomain d) (P : Pencil n) where
  embed : (Fin n → ℝ) →ₗ[ℝ] zeroGraph Ω
  stiffness (x) : ‖gradZero Ω (embed x)‖ ^ 2 = x ⬝ᵥ P.A.mulVec x
  mass (x) : ‖valueZero Ω (embed x)‖ ^ 2 = x ⬝ᵥ P.B.mulVec x

namespace Conforming

theorem injective (V : Conforming Ω P) : Function.Injective V.embed := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have hp := P.mass.dotProduct_mulVec_pos hn
  rw [star_trivial, ← V.mass, hx, map_zero, norm_zero, zero_pow (by decide)] at hp
  exact lt_irrefl _ hp

theorem upper (V : Conforming Ω P) (i : Fin n) (u : ℝ)
    (hu : Indexed.negIndex (u • P.B - P.A) ≤ n - 1 - i.val) :
    SpecGeo.level Ω (ordinal i) ≤ u := by
  obtain ⟨f, hf, h⟩ := trial_of_inertia (k := i.val + 1) (u • P.B - P.A) (by omega)
  refine SpecGeo.upper_of_injection Ω (V.embed.comp f) (V.injective.comp hf)
    (by rw [Module.finrank_pi, Fintype.card_fin]; rfl) ?_
  intro x hx
  have hne := (map_ne_zero_iff _ (SpecGeo.Pullback.value_injective Ω)).mpr
    ((map_ne_zero_iff _ V.injective).mpr ((map_ne_zero_iff _ hf).mpr hx))
  change variationalRayleighQuotient (SpecGeo.problem Ω) (V.embed (f x)) ≤ _
  rw [SpecGeo.Pullback.quotient, div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)),
    V.stiffness, V.mass]
  have hx' := h x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hx'
  exact hx'

/-- Orthogonality and a uniform L² estimate on the energy projection residual. -/
structure Projection (V : Conforming Ω P) (C : ℝ) where
  coeff : zeroGraph Ω →ₗ[ℝ] (Fin n → ℝ)
  orthogonal (x) (y) :
    inner ℝ (gradZero Ω (V.embed y)) (gradZero Ω (x - V.embed (coeff x))) = 0
  error (x) :
    ‖valueZero Ω (x - V.embed (coeff x))‖ ≤ C * ‖gradZero Ω (x - V.embed (coeff x))‖

/-- The scalar loss in the projection estimate comes from a single square. -/
private theorem correction {l C t a b A E : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hm : t ≤ a + C * b) (ha : l * a ^ 2 ≤ A) (he : A + b ^ 2 = E) :
    l * t ^ 2 ≤ (1 + l * C ^ 2) * E := by
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hm 2) hl).trans ?_
  nlinarith only [sq_nonneg (b - l*C*a),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + l * C ^ 2 by positivity)]

theorem Projection.bound {V : Conforming Ω P} {C l : ℝ} (R : V.Projection C) (hl : 0 ≤ l)
    (x : zeroGraph Ω) (hx : x ≠ 0)
    (h : 0 ≤ R.coeff x ⬝ᵥ (P.A - l • P.B).mulVec (R.coeff x)) :
    l / (1 + l * C ^ 2) ≤ variationalRayleighQuotient (SpecGeo.problem Ω) x := by
  let y := V.embed (R.coeff x)
  have hs : y + (x - y) = x := add_sub_cancel _ _
  have hm : ‖valueZero Ω x‖ ≤ ‖valueZero Ω y‖ + C * ‖gradZero Ω (x - y)‖ := by
    refine le_trans ?_ (add_le_add_right (R.error x) _)
    simpa only [← map_add, hs] using norm_add_le (valueZero Ω y) (valueZero Ω (x - y))
  have he : ‖gradZero Ω y‖^2 + ‖gradZero Ω (x - y)‖^2 = ‖gradZero Ω x‖^2 := by
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_real (R.orthogonal x (R.coeff x))
    simpa only [← map_add, ← sq, y, add_sub_cancel] using hh.symm
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg, ← V.mass, ← V.stiffness] at h
  have hv := (map_ne_zero_iff _ (SpecGeo.Pullback.value_injective Ω)).mpr hx
  rw [SpecGeo.Pullback.quotient, div_le_div_iff₀ (by positivity)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)), mul_comm _ (1 + l * C^2)]
  exact correction hl (norm_nonneg _) hm h he

theorem Projection.lower {V : Conforming Ω P} {C : ℝ} (R : V.Projection C) (i : Fin n)
    {l : ℝ} (hl : 0 ≤ l) (hlo : Indexed.negIndex (P.A - l • P.B) ≤ i.val) :
    l / (1 + l * C ^ 2) ≤ SpecGeo.level Ω (ordinal i) := by
  apply SpecGeo.lower_of_trials
  intro L
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  have hd : Module.finrank ℝ L.carrier = i.val + 1 := by
    rw [Module.finrank_eq_card_basis L.basis, Fintype.card_fin]
    rfl
  obtain ⟨x, hx, h⟩ := witness_of_inertia (P.A - l • P.B) (by rw [hd]; exact Nat.lt_succ_of_le hlo)
    (R.coeff.comp L.carrier.subtype)
  exact ⟨x, hx, R.bound hl x (fun e => hx (Subtype.ext e)) h⟩

/-- The same endpoint counts as Intval2Lean's ranked_of_inertia, now bounding
the continuum level. Endpoints may themselves be generalized eigenvalues. -/
theorem Projection.enclosure {V : Conforming Ω P} {C : ℝ} (R : V.Projection C) (i : Fin n)
    (s : Box) (hl : 0 ≤ (s.lo : ℝ))
    (hlo : Indexed.negIndex (P.A - (s.lo : ℝ) • P.B) ≤ i.val)
    (hup : Indexed.negIndex ((s.hi : ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    SpecGeo.level Ω (ordinal i) ∈ Set.Icc ((s.lo : ℝ) / (1 + (s.lo : ℝ) * C ^ 2)) (s.hi : ℝ) :=
  ⟨R.lower i hl hlo, V.upper i _ hup⟩

end Conforming
end ShapeAnalysis.Verified
