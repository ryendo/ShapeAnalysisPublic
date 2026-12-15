import ShapeAnalysis.Variation.Secant
import ShapeAnalysis.Variation.StrictTriangle

/-! Explicit remainder constants for relative levels in the two-parameter chart. -/
noncomputable section
open Set SpectralGeometry
namespace ShapeAnalysis.Triangle
open SpecGeo FEM

/-- One fixed window isolates the same rank throughout a doubled chart ball. -/
structure ChartGap (T : Triangle) (k : SpectralIndex) (r a b κ : ℝ) : Prop where
  radius : 0 < r
  small : 2*r < 1
  step : 12 * ((1-2*r)⁻¹ * (3*r)) ≤ κ
  window : ∀ y : Plane, ‖y‖ ≤ 2*r →
    IsolatedLevel (T.vary y).domain k a b ∧
    RelativeGap ((T.vary y).eigenvalue k) a b κ

variable {T : Triangle} {k : SpectralIndex} {r a b κ C : ℝ}

theorem chartGap_of_bounds (n : ℕ) {p l u q : ℝ}
    (hp : ∀ h : 0 < n, T.eigenvalue ⟨n,h⟩ ≤ p)
    (hk : T.eigenvalue ⟨n+1,by omega⟩ ∈ Icc l u)
    (hn : q ≤ T.eigenvalue ⟨n+2,by omega⟩)
    (h : 0 < r ∧ 2*r < 1 ∧ 12*((1-2*r)⁻¹*(3*r)) ≤ κ ∧ 0 < κ ∧ κ ≤ 1 ∧
      p/(1-2*r)^2 ≤ a ∧ a < l/(1+2*r)^2 ∧ u/(1-2*r)^2 < b ∧ b < q/(1+2*r)^2 ∧
      (1+κ)*a ≤ (1-κ)*(l/(1+2*r)^2) ∧ (1+κ)*(u/(1-2*r)^2) ≤ (1-κ)*b) :
    ChartGap T ⟨n+1,by omega⟩ r a b κ := by
  obtain ⟨hr,hs,ht,hκ,hκ',hp',hl,hu,hn',ha,hb⟩ := h
  refine ⟨hr,hs,ht,?_⟩
  intro y hy
  have he := T.vary_enclosure ⟨n+1,Nat.succ_pos _⟩ hy hs
  have hlo := (div_le_div_of_nonneg_right hk.1 (sq_nonneg _)).trans he.1
  have hhi := he.2.trans (div_le_div_of_nonneg_right hk.2 (sq_nonneg _))
  refine ⟨IsolatedLevel.of_neighbors _ n ?_ ⟨hl.trans_le hlo,hhi.trans_lt hu⟩ ?_,
    hκ,hκ',ha.trans (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hκ')),
    (mul_le_mul_of_nonneg_left hhi (by positivity)).trans hb⟩
  · intro h
    exact (T.vary_enclosure ⟨n,h⟩ hy hs).2.trans
      ((div_le_div_of_nonneg_right (hp h) (sq_nonneg _)).trans hp')
  · exact hn'.trans_le ((div_le_div_of_nonneg_right hn (sq_nonneg _)).trans
      (T.vary_enclosure ⟨n+2,Nat.succ_pos _⟩ hy hs).1)

def relativeLevel (T : Triangle) (k : SpectralIndex) (x : Plane) : ℝ :=
  (T.vary x).eigenvalue k / T.eigenvalue k

def levelRate (T : Triangle) (k : SpectralIndex) : Plane →L[ℝ] ℝ :=
  (T.eigenvalue k)⁻¹ • fderiv ℝ (fun z => (T.vary z).eigenvalue k) 0

@[simp] theorem relativeLevel_zero (T : Triangle) (k : SpectralIndex) :
    T.relativeLevel k 0 = 1 := by
  simp [relativeLevel,div_self (T.eigenvalue_pos k).ne']

theorem levelRate_axis (T : Triangle) (k : SpectralIndex) (i : Fin 2) :
    T.levelRate k (axis i) = T.slope k i / T.eigenvalue k := by
  simp only [levelRate,slope,smul_apply,smul_eq_mul,div_eq_inv_mul]

/-- Relative levels have derivative of norm at most two at the origin. -/
theorem ChartGap.rate (h : ChartGap T k r a b κ) (v : Plane) :
    |T.levelRate k v| ≤ 2 * ‖v‖ := by
  obtain ⟨u,hu⟩ := unitMode_exists T.domain k
  have hi := (h.window 0 (by simp; linarith [h.radius])).1
  rw [vary_zero] at hi
  have hp := T.eigenvalue_pos k
  rw [levelRate,(vary_derivative (T := T) hi hu).fderiv,smul_apply,smul_eq_mul,
    abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_le_iff₀ hp]
  have hb := affineRate_bound u (velocity v)
  rw [hu.energy] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (velocity_bound v) (by norm_num)) hp.le)

private def tangent (T : Triangle) (k : SpectralIndex) (y : Plane) : Plane →L[ℝ] ℝ :=
  (T.eigenvalue k)⁻¹ •
    ((fderiv ℝ (fun z => ((T.vary y).vary z).eigenvalue k) 0).comp
      ((1+y 1)⁻¹ • ContinuousLinearMap.id ℝ Plane))

private theorem estimate (h : ChartGap T k r a b κ)
    (hc : (8+72/κ)*((1-2*r)⁻¹)^4 ≤ C) {x y : Plane} (hy : ‖y‖ ≤ r) (hx : ‖x‖ ≤ 2*r) :
    |T.relativeLevel k x - T.relativeLevel k y - tangent T k y (x-y)| ≤ C * ‖x-y‖^2 := by
  have hr := h.radius
  have hs := h.small
  have hy' : ‖y‖ ≤ 2*r := by linarith
  obtain ⟨iso,gap⟩ := h.window y hy'
  have hd : 0 < 1-2*r := by linarith
  have hy₁ : 1-2*r ≤ 1+y 1 := by
    have ht := PiLp.norm_apply_le y (1 : Fin 2)
    rw [Real.norm_eq_abs] at ht
    linarith [(abs_le.mp ht).1]
  have hp := hd.trans_le hy₁
  let t := (1+y 1)⁻¹
  let D := (1-2*r)⁻¹
  have hD : 0 < D := inv_pos.mpr hd
  let A := velocity (t • (x-y))
  have ha : ‖A‖ ≤ D * ‖x-y‖ := by
    apply (velocity_bound _).trans
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ t from (inv_pos.mpr hp).le)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hp hd).mpr hy₁) (norm_nonneg _)
  have ht : 12 * ‖A‖ ≤ κ := by
    refine le_trans (mul_le_mul_of_nonneg_left (ha.trans ?_) (by norm_num)) h.step
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x y]) hD.le
  obtain ⟨u,hu⟩ := unitMode_exists (T.vary y).domain k
  have he := deform_expansion (T := T.vary y) iso hu gap ht
  rw [← vary_rebase T (hx.trans_lt hs) (hy'.trans_lt hs) hp (by linarith [gap.small] : ‖A‖ < 1)] at he
  have heig := T.eigenvalue_pos k
  have hyu : (T.vary y).eigenvalue k ≤ D^2 * T.eigenvalue k := by
    unfold D
    rw [inv_pow,← div_eq_inv_mul]
    exact (T.vary_enclosure k hy' hs).2
  have hκ := gap.pos
  have ht' : tangent T k y (x-y) = affineRate u A / T.eigenvalue k := by
    rw [tangent,(vary_derivative (T := T.vary y) iso hu).fderiv,div_eq_inv_mul]
    rfl
  rw [ht',relativeLevel,relativeLevel,← sub_div,← sub_div,abs_div,abs_of_pos heig,div_le_iff₀ heig]
  refine he.trans ?_
  calc
    _ ≤ (8+72/κ)*(D^2*T.eigenvalue k)*(D*‖x-y‖)^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hyu (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg _) (by positivity)
    _ = (8+72/κ)*D^4 * ‖x-y‖^2 * T.eigenvalue k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) heig.le

theorem ChartGap.control (h : ChartGap T k r a b κ)
    (hc : (8+72/κ)*((1-2*r)⁻¹)^4 ≤ C) :
    QuadraticControl (T.relativeLevel k) (T.levelRate k) r C := by
  have hk := (h.window 0 (by simp; linarith [h.radius])).2.pos
  refine ⟨h.radius,le_trans (by positivity) hc,?_,fun y hy => ⟨tangent T k y,fun _ hx =>
    estimate h hc hy hx⟩⟩
  intro z hz
  simpa only [tangent,vary_zero,sub_zero,PiLp.zero_apply,add_zero,inv_one,one_smul,
    ContinuousLinearMap.comp_id,levelRate] using
      estimate h hc (y := 0) (by simpa using h.radius.le) hz

end ShapeAnalysis.Triangle
