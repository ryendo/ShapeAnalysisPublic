import ShapeAnalysis.Spectrum.Gap
import ShapeAnalysis.Variation.Eigenbranch

/-! A derivative enclosure with a computable centre, using only trial data and spectral bounds. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev Filter Topology
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} {Ω : EuclideanDomain d}

/-- Squared error in the full graph norm. -/
def errorSq (l U g : ℝ) : ℝ := U - l + 2 * (1 + U) * ((U - l) / (g - l))

private theorem perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A' M' : Form E) {u x : E} {l r U e : ℝ} (hl : l ≤ r) (h₁ : r ≤ U)
    (hb : ‖u‖^2 ≤ 1 + U) (hc : ‖x‖^2 ≤ 1 + U) (herr : ‖u - x‖^2 ≤ e) :
    |(A' u u - r * M' u u) - (A' x x - l * M' x x)| ≤
      ‖A' - l • M'‖ * (2 * Real.sqrt (1 + U)) * Real.sqrt e
      + (U-l) * (‖M'‖ * (1 + U)) := by
  let B := A' - l • M'
  have diff : (A' u u - r * M' u u) - (A' x x - l * M' x x) =
      (B u u - B x x) - (r - l) * M' u u := by
    simp only [B, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [diff]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (form_error B u x).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)) (Real.le_sqrt_of_sq_le herr)
      (norm_nonneg _) (by positivity))
    rw [two_mul]
    exact add_le_add (Real.le_sqrt_of_sq_le hb) (Real.le_sqrt_of_sq_le hc)
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl), ← Real.norm_eq_abs]
    refine mul_le_mul (sub_le_sub h₁ (le_refl l)) ?_ (norm_nonneg _) (sub_nonneg.mpr (hl.trans h₁))
    refine (M'.le_opNorm₂ _ _).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg M')

set_option maxHeartbeats 500000 in
/-- Bound the derivative of a branch pulled back to the reference domain.
The centre uses l in place of the unknown eigenvalue. -/
theorem derivative_error {A M : ℝ → Form (zeroGraph Ω)} {A' M' : Form (zeroGraph Ω)}
    {u : ℝ → zeroGraph Ω} {μ : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt A A' t) (hm : HasDerivAt M M' t) (hu : ContinuousAt u t)
    (energy : ∀ v w, A t v w = inner ℝ (gradZero Ω v) (gradZero Ω w))
    (mass : ∀ v w, M t v w = inner ℝ (valueZero Ω v) (valueZero Ω w))
    (eqn : ∀ᶠ s in 𝓝 t, ∀ v, A s (u s) v = μ s * M s (u s) v)
    (first : μ t = level Ω 1) (unit : ‖valueZero Ω (u t)‖ = 1)
    (x : zeroGraph Ω) (hx : ‖valueZero Ω x‖ = 1)
    (hsign : 0 ≤ inner ℝ (valueZero Ω (u t)) (valueZero Ω x))
    {l U g : ℝ} (hl : l ≤ level Ω 1) (hU : ‖gradZero Ω x‖ ^ 2 ≤ U)
    (hg : g ≤ level Ω 2) (gap : U < g) :
    |deriv μ t - (A' x x - l * M' x x)| ≤
      ‖A' - l • M'‖ * (2 * Real.sqrt (1 + U)) * Real.sqrt (errorSq l U g)
      + (U-l) * (‖M'‖ * (1 + U)) := by
  have he := eqn.self_of_nhds
  have hs : GroundState Ω (u t) := by
    refine ⟨unit, fun v => ?_⟩
    rw [← energy, ← mass, he, first]
  have hn : M t (u t) (u t) = 1 := by rw [mass, real_inner_self_eq_norm_sq, unit, one_pow]
  have hleft (v) : A t v (u t) = μ t * M t v (u t) := by
    rw [energy, mass, real_inner_comm, hs.equation, real_inner_comm (valueZero Ω (u t)), first]
  have hd := eigenbranch_hasDerivAt ha hm hu hn hleft eqn
  have h₁ := (level_one_le x hx).trans hU
  have hb : ‖u t‖^2 ≤ 1 + U := by
    rw [Pullback.norm_sq, unit, hs.energy, one_pow]
    exact add_le_add_right h₁ _
  have hc : ‖x‖^2 ≤ 1 + U := by
    rw [Pullback.norm_sq, hx, one_pow]
    exact add_le_add_right hU _
  have herr : ‖u t - x‖^2 ≤ errorSq l U g := by
    obtain ⟨hv, hw⟩ := hs.error x hx hl hU hg gap hsign
    rw [Pullback.norm_sq, errorSq]
    linarith only [hv, hw]
  rw [hd.deriv, first]
  exact perturbation A' M' hl h₁ hb hc herr

end ShapeAnalysis.SpecGeo
