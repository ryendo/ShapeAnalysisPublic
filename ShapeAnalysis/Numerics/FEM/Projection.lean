import ShapeAnalysis.Numerics.FEM.Ritz

/-! Canonical construction of the energy projection into a conforming trial space. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean
namespace ShapeAnalysis

theorem SpecGeo.grad_injective {d : ℕ} (Ω : EuclideanDomain d) :
    Function.Injective (gradZero Ω) := by
  obtain ⟨c, hc, h⟩ := @Sobolev.poincare d Ω (realization Ω)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : c * ‖x‖ * ‖x‖ ≤ inner ℝ (gradZero Ω x) (gradZero Ω x) := h x
  rw [hx, inner_zero_left] at he
  by_contra hn
  exact (mul_pos (mul_pos hc (norm_pos_iff.mpr hn)) (norm_pos_iff.mpr hn)).not_ge he

namespace Verified.Conforming
variable {d n : ℕ} {Ω : EuclideanDomain d} {P : Pencil n} (V : Conforming Ω P)

/-- The mesh-specific obligation only concerns the energy-orthogonal complement. -/
def ErrorBound (C : ℝ) : Prop := ∀ w : zeroGraph Ω,
    (∀ y, inner ℝ (gradZero Ω (V.embed y)) (gradZero Ω w) = 0) →
    ‖valueZero Ω w‖ ≤ C * ‖gradZero Ω w‖

/-- Solve the discrete Poisson problem by projecting an equilibrated flux. -/
def solve (V : Conforming Ω P) : EuclideanGradL2 Ω →ₗ[ℝ] (Fin n → ℝ) :=
  let G := (gradZero Ω).toLinearMap.comp V.embed
  have hG : Function.Injective G := (SpecGeo.grad_injective Ω).comp V.injective
  (LinearEquiv.ofInjective G hG).symm.toLinearMap.comp
    G.range.orthogonalProjectionOnto.toLinearMap

theorem solve_orthogonal (V : Conforming Ω P) (σ : EuclideanGradL2 Ω) (y) :
    inner ℝ (gradZero Ω (V.embed y)) (σ - gradZero Ω (V.embed (V.solve σ))) = 0 := by
  let G := (gradZero Ω).toLinearMap.comp V.embed
  have hG : Function.Injective G := (SpecGeo.grad_injective Ω).comp V.injective
  have ht : gradZero Ω (V.embed (V.solve σ)) = G.range.starProjection σ := by
    rw [Submodule.starProjection_apply]
    exact LinearEquiv.ofInjective_symm_apply G (h := hG) _
  rw [ht]
  exact (G.range.mem_orthogonal _).mp (G.range.sub_starProjection_mem_orthogonal _)
    (G y) ⟨y,rfl⟩

/-- Compose the discrete solver with the gradient for the Ritz projection. -/
def ritz {C : ℝ} (h : V.ErrorBound C) : V.Projection C := by
  let T := V.solve.comp (gradZero Ω).toLinearMap
  have ortho (x : zeroGraph Ω) (y) :
      inner ℝ (gradZero Ω (V.embed y)) (gradZero Ω (x - V.embed (T x))) = 0 := by
    rw [map_sub]
    exact V.solve_orthogonal (gradZero Ω x) y
  exact ⟨T, ortho, fun x => h _ (ortho x)⟩

/-- A verified pencil interval and an error constant yield a continuum interval
without requiring any spectral comparison as an additional hypothesis. -/
theorem enclosure {C : ℝ} (h : V.ErrorBound C) (i : Fin n)
    (s : Box) (hl : 0 ≤ (s.lo : ℝ))
    (hlo : Indexed.negIndex (P.A - (s.lo : ℝ) • P.B) ≤ i.val)
    (hup : Indexed.negIndex ((s.hi : ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    SpecGeo.level Ω (ordinal i) ∈ Set.Icc ((s.lo : ℝ) / (1 + (s.lo : ℝ) * C ^ 2)) (s.hi : ℝ) :=
  (V.ritz h).enclosure i s hl hlo hup

end Verified.Conforming
end ShapeAnalysis
