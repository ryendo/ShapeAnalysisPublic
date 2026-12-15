import ShapeAnalysis.Spectrum.Comparison

/-! A posteriori error for a normalized first Dirichlet eigenfunction. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo

variable {d : ℕ} {Ω : EuclideanDomain d}

/-- Normalization is in L². The equation is tested against the full Dirichlet space. -/
structure GroundState (Ω : EuclideanDomain d) (u : zeroGraph Ω) : Prop where
  unit : ‖valueZero Ω u‖ = 1
  equation (v : zeroGraph Ω) :
    inner ℝ (gradZero Ω u) (gradZero Ω v) = level Ω 1 * inner ℝ (valueZero Ω u) (valueZero Ω v)

theorem exists_oriented (Ω : EuclideanDomain d) (x : zeroGraph Ω) :
    ∃ u, GroundState Ω u ∧ 0 ≤ inner ℝ (valueZero Ω u) (valueZero Ω x) := by
  obtain ⟨r, hr, _, v, hv, he⟩ := Dirichlet.all_levels Ω 1
  have h : level Ω 1 = r := Option.some.inj ((level_spec Ω 1).symm.trans hr)
  subst r
  change valueZero Ω v ≠ 0 at hv
  let a := ‖valueZero Ω v‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hu (c : ℝ) (hc : |c| = a) : GroundState Ω (c • v) := by
    constructor
    · rw [map_smul, norm_smul, Real.norm_eq_abs, hc]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    · intro z
      have hz : inner ℝ (gradZero Ω v) (gradZero Ω z) =
          level Ω 1 * inner ℝ (valueZero Ω v) (valueZero Ω z) := he z
      rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, hz, mul_left_comm]
  rcases le_total 0 (inner ℝ (valueZero Ω v) (valueZero Ω x)) with hp | hn
  · exact ⟨_, hu a (abs_of_pos ha), by rw [map_smul, real_inner_smul_left]; exact mul_nonneg ha.le hp⟩
  · exact ⟨_, hu (-a) ((abs_neg _).trans (abs_of_pos ha)), by
      rw [map_smul, real_inner_smul_left]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hn⟩

variable {u : zeroGraph Ω} (hu : GroundState Ω u)
include hu

theorem GroundState.energy : ‖gradZero Ω u‖^2 = level Ω 1 := by
  simpa only [real_inner_self_eq_norm_sq, hu.unit, one_pow, mul_one] using hu.equation u

omit hu in
private theorem orth_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v w : H} (h : inner ℝ v w = 0) (a b : ℝ) :
    ‖a • v + b • w‖^2 = a^2 * ‖v‖^2 + b^2 * ‖w‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero,
    mul_zero, add_zero, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

/-- A strict gap makes the orthogonal complement coercive at the second level. -/
theorem GroundState.complement (gap : level Ω 1 < level Ω 2) (w : zeroGraph Ω)
    (hw : inner ℝ (valueZero Ω u) (valueZero Ω w) = 0) :
    level Ω 2 * ‖valueZero Ω w‖^2 ≤ ‖gradZero Ω w‖^2 := by
  by_cases hz : w = 0
  · simp [hz]
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (Pullback.value_injective Ω)).mpr hz))
  let f : ℝ × ℝ →ₗ[ℝ] zeroGraph Ω :=
    (LinearMap.toSpanSingleton ℝ _ u).coprod (LinearMap.toSpanSingleton ℝ _ w)
  have hm (p : ℝ × ℝ) : ‖valueZero Ω (f p)‖^2 =
      p.1^2 + p.2^2 * ‖valueZero Ω w‖^2 := by
    change ‖valueZero Ω (p.1 • u + p.2 • w)‖^2 = _
    rw [map_add, map_smul, map_smul, orth_sq hw, hu.unit, one_pow, mul_one]
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p he
    have h := hm p
    rw [he, map_zero, norm_zero, zero_pow (by decide)] at h
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hp.le)).mp h.symm
    exact Prod.ext (sq_eq_zero_iff.mp h₁) (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂).resolve_right hp.ne'))
  let q := ‖gradZero Ω w‖^2 / ‖valueZero Ω w‖^2
  have hl : level Ω 2 ≤ max (level Ω 1) q := by
    refine upper_of_injection Ω f hf (by rw [Module.finrank_prod]; norm_num) ?_
    intro p he
    have hne := (map_ne_zero_iff _ (Pullback.value_injective Ω)).mpr ((map_ne_zero_iff f hf).mpr he)
    have hg : inner ℝ (gradZero Ω u) (gradZero Ω w) = 0 := by rw [hu.equation, hw, mul_zero]
    rw [Pullback.quotient, div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)), hm]
    change ‖gradZero Ω (p.1 • u + p.2 • w)‖^2 ≤ _
    rw [map_add, map_smul, map_smul, orth_sq hg, hu.energy, mul_add, mul_comm (p.1^2),
      mul_left_comm _ (p.2^2)]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp (le_max_right _ q)) (sq_nonneg _))
  exact (le_div_iff₀ hp).mp ((le_max_iff.mp hl).resolve_left gap.not_ge)

omit hu in
theorem level_one_le (x : zeroGraph Ω) (hx : ‖valueZero Ω x‖ = 1) :
    level Ω 1 ≤ ‖gradZero Ω x‖^2 := by
  let f := LinearMap.toSpanSingleton ℝ (zeroGraph Ω) x
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    have h := congrArg (fun z => ‖valueZero Ω z‖) ha
    change ‖valueZero Ω (a • x)‖ = ‖valueZero Ω 0‖ at h
    simpa [map_smul, norm_smul, hx] using h
  refine upper_of_injection Ω f hf (by simp) ?_
  intro a ha
  rw [Pullback.quotient]
  change ‖gradZero Ω (a • x)‖ ^ 2 / ‖valueZero Ω (a • x)‖ ^ 2 ≤ _
  rw [map_smul, map_smul, norm_smul, norm_smul, hx, mul_one, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]

theorem GroundState.error (x : zeroGraph Ω) (hx : ‖valueZero Ω x‖ = 1)
    {l U g : ℝ} (hl : l ≤ level Ω 1) (hU : ‖gradZero Ω x‖ ^ 2 ≤ U)
    (hg : g ≤ level Ω 2) (gap : U < g)
    (hsign : 0 ≤ inner ℝ (valueZero Ω u) (valueZero Ω x)) :
      ‖valueZero Ω (u - x)‖^2 ≤ 2 * ((U-l)/(g-l)) ∧
      ‖gradZero Ω (u - x)‖^2 ≤ U-l + 2 * U * ((U-l)/(g-l)) := by
  have h₁ := (level_one_le x hx).trans hU
  have hgap := h₁.trans_lt (gap.trans_le hg)
  let a := inner ℝ (valueZero Ω u) (valueZero Ω x)
  let w := x - a • u
  have hw : inner ℝ (valueZero Ω u) (valueZero Ω w) = 0 := by
    rw [show w = x - a • u from rfl, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu.unit, one_pow, mul_one, sub_self]
  have hwv : ‖valueZero Ω w‖^2 = 1 - a^2 := by
    unfold w
    rw [map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
      norm_smul, hx, hu.unit, Real.norm_eq_abs, mul_one, sq_abs]
    unfold a
    ring
  have hwg : ‖gradZero Ω w‖^2 = ‖gradZero Ω x‖^2 - level Ω 1 * a^2 := by
    unfold w
    rw [map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
      hu.equation, norm_smul, mul_pow, hu.energy, Real.norm_eq_abs, sq_abs]
    unfold a
    ring
  have hratio : 1 - a^2 ≤ (U-l)/(g-l) := by
    have hb := (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans (hu.complement hgap w hw)
    rw [hwv, hwg] at hb
    apply (le_div_iff₀ (sub_pos.mpr ((hl.trans h₁).trans_lt gap))).mpr
    nlinarith only [hb, hU, mul_le_mul_of_nonneg_right hl (sq_nonneg a)]
  have ha : 1 - a ≤ (U-l)/(g-l) := by
    have ha0 : 0 ≤ a := hsign
    have ha1 : a ≤ 1 := by nlinarith only [hwv, sq_nonneg ‖valueZero Ω w‖]
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left ha1 ha0] : 1-a ≤ 1-a^2) hratio
  constructor
  · rw [map_sub, norm_sub_sq_real, hu.unit, hx]
    change 1^2 - 2 * a + 1^2 ≤ _
    linarith
  · have hp := level_pos Ω 1
    have hr := mul_le_mul h₁ ha (by
      have hv : 0 ≤ 1 - a^2 := hwv ▸ sq_nonneg _
      nlinarith) (hp.le.trans h₁)
    rw [map_sub, norm_sub_sq_real, hu.energy, hu.equation]
    change level Ω 1 - 2 * (level Ω 1 * a) + ‖gradZero Ω x‖ ^ 2 ≤ _
    linarith only [hr, hU, hl]

omit hu in
/-- The input is a normalized trial function, a lower bound for each of the first
two levels and an energy upper bound strictly below the second lower bound.
The sign is chosen to give nonnegative correlation with the trial function. -/
theorem groundState_error (x : zeroGraph Ω) (hx : ‖valueZero Ω x‖ = 1)
    {l U g : ℝ} (hl : l ≤ level Ω 1) (hU : ‖gradZero Ω x‖ ^ 2 ≤ U)
    (hg : g ≤ level Ω 2) (gap : U < g) :
    ∃ u, GroundState Ω u ∧ 0 ≤ inner ℝ (valueZero Ω u) (valueZero Ω x) ∧
      ‖valueZero Ω (u - x)‖^2 ≤ 2 * ((U-l)/(g-l)) ∧
      ‖gradZero Ω (u - x)‖^2 ≤ U-l + 2 * U * ((U-l)/(g-l)) := by
  obtain ⟨u, hu, hsign⟩ := exists_oriented Ω x
  exact ⟨u, hu, hsign, hu.error x hx hl hU hg gap hsign⟩

end ShapeAnalysis.SpecGeo
