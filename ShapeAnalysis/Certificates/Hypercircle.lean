import ShapeAnalysis.Numerics.FEM.Projection

/-! Hypercircle estimates for the energy-orthogonal complement of a conforming space. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix
namespace ShapeAnalysis.Verified.Conforming
variable {d n m : ℕ} {Ω : EuclideanDomain d} {P : Pencil n} {V : Conforming Ω P}

/-- Projected data, equilibrated fluxes and a trial solution for each load.
The squared data approximation constant is H. Equilibrium uses the sign
convention -div(flux x) = load x in the weak sense. -/
structure Reconstruction (V : Conforming Ω P) (m : ℕ) (H : ℝ) where
  load : (Fin m → ℝ) →ₗ[ℝ] EuclideanL2 Ω
  flux : (Fin m → ℝ) →ₗ[ℝ] EuclideanGradL2 Ω
  trial : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  data (w : zeroGraph Ω) : ∃ x,
    ‖valueZero Ω w - load x‖^2 ≤ H * ‖gradZero Ω w‖^2
  balance (x) (w : zeroGraph Ω) : inner ℝ (flux x) (gradZero Ω w) =
    inner ℝ (load x) (valueZero Ω w)

namespace Reconstruction
variable {H K : ℝ} (R : V.Reconstruction m H)

/-- Any approximant suffices. Orthogonality is recovered by projection to the
finite-dimensional load space, including when the load columns are dependent. -/
theorem projected (w : zeroGraph Ω) : ∃ x,
    inner ℝ (R.load x) (valueZero Ω w - R.load x) = 0 ∧
    ‖valueZero Ω w - R.load x‖^2 ≤ H * ‖gradZero Ω w‖^2 := by
  let U := R.load.range
  let f := valueZero Ω w
  obtain ⟨x,hx⟩ : U.starProjection f ∈ R.load.range := by
    rw [Submodule.starProjection_apply]
    exact (U.orthogonalProjectionOnto f).property
  refine ⟨x, ?_, ?_⟩
  · rw [hx]
    exact (U.mem_orthogonal _).mp (U.sub_starProjection_mem_orthogonal f)
      _ ⟨x,hx⟩
  obtain ⟨y,hy⟩ := R.data w
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hy
  rw [hx, U.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩ (⟨R.load y,y,rfl⟩ : U)

def defect (x : Fin m → ℝ) := R.flux x - gradZero Ω (V.embed (R.trial x))

/-- A finite positive-semidefinite test gives the squared reconstruction constant K.
The matrices must be assembled for the actual load and flux difference. -/
theorem of_psd (M G : Reals m m)
    (hm : ∀ x, ‖R.load x‖^2 = x ⬝ᵥ M.mulVec x)
    (hg : ∀ x, ‖R.defect x‖^2 = x ⬝ᵥ G.mulVec x)
    (hp : (K • M - G).PosSemidef) (x) :
    ‖R.defect x‖^2 ≤ K * ‖R.load x‖^2 := by
  have h := hp.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg, ← hm, ← hg] at h
  exact h

theorem error_sq (hk : 0 ≤ K) (h : ∀ x, ‖R.defect x‖^2 ≤ K * ‖R.load x‖^2)
    (w : zeroGraph Ω) (hw : ∀ y, inner ℝ (gradZero Ω (V.embed y)) (gradZero Ω w) = 0) :
    ‖valueZero Ω w‖^2 ≤ (H+K) * ‖gradZero Ω w‖^2 := by
  obtain ⟨x,hx,he⟩ := R.projected w
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at hx
  have hb : inner ℝ (R.defect x) (gradZero Ω w) = ‖R.load x‖^2 := by
    rw [defect, inner_sub_left, hw, sub_zero, R.balance, hx]
  have hs : ‖R.load x‖^2 ≤ K * ‖gradZero Ω w‖^2 := by
    by_cases hz : R.load x = 0
    · rw [hz, norm_zero, zero_pow (by decide)]
      positivity
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (R.defect x) (gradZero Ω w))
    rw [hb] at hcs
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    calc
      _ ≤ (‖R.defect x‖ * ‖gradZero Ω w‖)^2 := by
        rw [← sq]; exact pow_le_pow_left₀ (sq_nonneg _) hcs 2
      _ ≤ K * ‖R.load x‖^2 * ‖gradZero Ω w‖^2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
      _ = _ := by ring
  rw [norm_sub_sq_real, real_inner_comm, hx] at he
  linarith

theorem error (hH : 0 ≤ H) (hk : 0 ≤ K) (h : ∀ x, ‖R.defect x‖^2 ≤ K * ‖R.load x‖^2) :
    V.ErrorBound (Real.sqrt (H+K)) := by
  intro w hw
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (add_nonneg hH hk)]
  exact R.error_sq hk h w hw

/-- A family with squared constants bounded by αh² and βh² has an
energy-projection error bound proportional to the mesh diameter h. -/
theorem mesh_error {a b h : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : H ≤ a*h^2) (hg : ∀ x, ‖R.defect x‖^2 ≤ (b*h^2) * ‖R.load x‖^2) :
    V.ErrorBound (Real.sqrt (a+b)*h) := by
  intro w hw
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (add_nonneg ha hb), add_mul a]
  exact (R.error_sq (by positivity) hg w hw).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _))

theorem enclosure (hH : 0 ≤ H) (hk : 0 ≤ K)
    (h : ∀ x, ‖R.defect x‖^2 ≤ K * ‖R.load x‖^2)
    (i : Fin n) (s : Box) (hl : 0 ≤ (s.lo:ℝ))
    (hlo : Indexed.negIndex (P.A - (s.lo:ℝ) • P.B) ≤ i.val)
    (hup : Indexed.negIndex ((s.hi:ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    SpecGeo.level Ω (ordinal i) ∈ Set.Icc ((s.lo:ℝ) / (1 + (s.lo:ℝ)*(H+K))) (s.hi:ℝ) := by
  simpa only [Real.sq_sqrt (add_nonneg hH hk)] using
    V.enclosure (R.error hH hk h) i s hl hlo hup

end Reconstruction
end ShapeAnalysis.Verified.Conforming
