import ShapeAnalysis.Schrodinger.Molecule
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Force of a moving Coulomb centre on the trial domain.
A fixed pointwise majorant for all moving poles is unnecessary. Split off
a term with arbitrarily small integral by the uniform Hardy bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ShapeAnalysis.Schrodinger

private theorem moving_limit {α : Type} [MeasureSpace α] (f : ℝ → α → ℝ) (g : α → ℝ)
    (hf : ∀ t, Integrable (f t)) (hg : Integrable g)
    (hl : ∀ᵐ x, Tendsto (fun t => f t x) (𝓝[≠] 0) (𝓝 (g x)))
    (small : ∀ ε > (0:ℝ), ∃ (B : α → ℝ) (H : ℝ → α → ℝ), Integrable B ∧
      (∀ t, Integrable (H t)) ∧ (∀ t, (∫ x, H t x) ≤ ε) ∧ (∀ t x, 0 ≤ H t x) ∧
      ∀ᶠ t in 𝓝[≠] 0, ∀ᵐ x, ‖f t x‖ ≤ B x + H t x) :
    Tendsto (fun t => ∫ x, f t x) (𝓝[≠] 0) (𝓝 (∫ x, g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,H,hB,hH,hb,hp,hd⟩ := small (ε/2) (by positivity)
  let u := fun t x => max 0 (‖f t x - g x‖ - H t x)
  have hu (t) : AEStronglyMeasurable (u t) volume :=
    aestronglyMeasurable_const.sup
      (((hf t).sub' hg).norm.aestronglyMeasurable.sub (hH t).aestronglyMeasurable)
  have hbound : ∀ᶠ t in 𝓝[≠] 0, ∀ᵐ x, ‖u t x‖ ≤ ‖B x‖ + ‖g x‖ := by
    filter_upwards [hd] with t ht
    filter_upwards [ht] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ u t x from le_max_left _ _)]
    have hBx : B x ≤ ‖B x‖ := le_abs_self _
    exact max_le (by positivity) (by linarith only [hx,hBx,norm_sub_le (f t x) (g x)])
  have hlim : ∀ᵐ x, Tendsto (fun t => u t x) (𝓝[≠] 0) (𝓝 0) := by
    filter_upwards [hl] with x hx
    have h : Tendsto (fun t => ‖f t x - g x‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hx.sub_const (g x)).norm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => le_max_left _ _) (fun t => max_le (norm_nonneg _) (sub_le_self _ (hp t x)))
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖B x‖ + ‖g x‖) (Eventually.of_forall hu) hbound (hB.norm.add hg.norm) hlim
  rw [integral_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),hbound] with t he hbu
  have hi := (hB.norm.add hg.norm).mono' (hu t) hbu
  rw [dist_eq_norm,← integral_sub (hf t) hg]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _)
  have hh : (∫ x, ‖f t x - g x‖) ≤ ∫ x, u t x + H t x := by
    apply integral_mono ((hf t).sub' hg).norm (hi.add (hH t))
    intro x
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  rw [integral_add hi (hH t)] at hh
  linarith only [hh,he,hb t]

/-- Derivative of the positive attraction integral before multiplication
by the negative nuclear charge. The nucleus is at r • d. -/
def fieldDensity (d : Space) (r : ℝ) (v : Space → ℝ) (x : Space) :=
  v x^2 * inner ℝ (x-r • d) d / ‖x-r • d‖^3

variable {d : Space} {r : ℝ} {v : Space → ℝ}

theorem coulomb_deriv (v : Space → ℝ) {x : Space} (hx : x ≠ r • d) :
    HasDerivAt (fun t : ℝ => attraction (t • d) v x) (fieldDensity d r v x) r := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hs := ((hasDerivAt_id' r).smul_const d).const_sub x
  have h := hs.norm_sq.sqrt (by simpa using (sq_pos_of_pos hn).ne')
  simp only [one_smul,Real.sqrt_sq (norm_nonneg _),inner_neg_right] at h
  have hh := (hasDerivAt_const r (v x^2)).div h hn.ne'
  convert! hh using 1
  unfold fieldDensity
  field_simp
  ring

theorem field_le (hd : ‖d‖ = 1) (r : ℝ) (v : Space → ℝ) (x : Space) :
    ‖fieldDensity d r v x‖ ≤ inverseSquare (r • d) v x := by
  by_cases hx : x = r • d
  · simp [fieldDensity,inverseSquare,hx]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh := abs_real_inner_le_norm (x-r • d) d
  rw [hd,mul_one] at hh
  rw [fieldDensity,inverseSquare,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (pow_pos hn 3)]
  field_simp
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem field_int (hv : Slice v) (hd : ‖d‖ = 1) (r : ℝ) :
    Integrable (fieldDensity d r v) := by
  apply (hv.reg (r • d)).square.mono' _ (Eventually.of_forall (field_le hd r v))
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv.reg x).cont
  exact (show Measurable (fieldDensity d r v) by unfold fieldDensity; fun_prop).aestronglyMeasurable


private theorem scalar_bound {a b h s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (hh : h ≠ 0) (hsub : |a-b| ≤ |h|) (u : ℝ) :
    ‖h⁻¹ • (u^2/b-u^2/a)‖ ≤ s⁻¹ * (u^2/a^2) + s * (u^2/b^2) := by
  have he : u^2/b-u^2/a = u^2*(a-b)/(a*b) := by field_simp
  rw [he,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_inv,abs_div,
    abs_mul,abs_of_nonneg (sq_nonneg u),abs_of_pos (mul_pos ha hb)]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsub (sq_nonneg u)) (mul_pos ha hb).le)
    (inv_nonneg.mpr (abs_nonneg h))).trans
  have hh' := abs_pos.mpr hh
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg u) (sq_nonneg (b-s*a)),
    mul_nonneg (sq_nonneg u) (mul_nonneg (mul_pos ha hb).le hs.le)]

theorem attraction_deriv (hv : Slice v) (hd : ‖d‖ = 1) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, attraction (s • d) v x)
      (∫ x, fieldDensity d r v x) r := by
  let F := fun t : ℝ => attraction (t • d) v
  let L := fun t x => t⁻¹ • (F (r+t) x - F r x)
  have hi (t) : Integrable (L t) :=
    ((hv.potential ((r+t) • d)).sub' (hv.potential (r • d))).smul t⁻¹
  have hl : ∀ᵐ x, Tendsto (fun t => L t x) (𝓝[≠] 0) (𝓝 (fieldDensity d r v x)) := by
    filter_upwards [show ∀ᵐ x : Space, x ≠ r • d from by simp [ae_iff]] with x hx
    exact (coulomb_deriv v hx).tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have he (t : ℝ) : t⁻¹ • ((∫ x, attraction ((r+t) • d) v x) -
      (∫ x, attraction (r • d) v x)) = ∫ x, L t x := by
    rw [← integral_sub (hv.potential _) (hv.potential _),← integral_smul]
  simp_rw [he]
  apply moving_limit L _ hi (field_int hv hd r) hl
  intro ε hε
  let K := 4 * ∫ x, kin v x
  have hk : 0 ≤ K := mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  let s := ε/(K+1)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨fun x => s⁻¹ * inverseSquare (r • d) v x,
    fun t x => s * inverseSquare ((r+t) • d) v x, (hv.reg _).square.const_mul _,
    fun _ => (hv.reg _).square.const_mul _,?_,?_,?_⟩
  · intro t
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hardy (hv.reg _) hv.kinetic) hs.le).trans
    change s*K ≤ ε
    have he : s*(K+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  · intro t x
    unfold inverseSquare
    positivity
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [show ∀ᵐ x : Space, x ≠ r • d from by simp [ae_iff],
      show ∀ᵐ x : Space, x ≠ (r+t) • d from by simp [ae_iff]] with x hx hx'
    apply scalar_bound (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hx')) hs ht
    apply (abs_norm_sub_norm_le _ _).trans_eq
    rw [show x-r • d - (x-(r+t) • d) = t • d by rw [add_smul]; abel,
      norm_smul,hd,mul_one,Real.norm_eq_abs]

def field (d : Space) (r : ℝ) (v : Space → ℝ) := ∫ x, fieldDensity d r v x

theorem norm_field (hv : Slice v) (hd : ‖d‖ = 1) (r : ℝ) :
    ‖field d r v‖ ≤ 4 * ∫ x, kin v x := by
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (field_int hv hd r).norm (hv.reg _).square (field_le hd r v)).trans
    (hardy (hv.reg _) hv.kinetic)

variable {n : ℕ} {s : Fin (n+1) → Bool} {u : Wave (n+1)}

def totalPotential (u : Wave (n+1)) (d : Space) (r : ℝ) :=
  ∑ i, ∫ y, ∫ x, attraction (r • d) (slice u i y) x

def totalField (u : Wave (n+1)) (d : Space) (r : ℝ) :=
  ∑ i, ∫ y, field d r (slice u i y)

/-- Integrate the three-dimensional derivative over all other electrons.
Only slice hypotheses from the original trial domain are used. -/
theorem electron_field (hu : Trial s u) (hd : ‖d‖ = 1) (r : ℝ) (i : Fin (n+1)) :
    Integrable (fun y => field d r (slice u i y)) ∧
    HasDerivAt (fun t : ℝ => ∫ y, ∫ x, attraction (t • d) (slice u i y) x)
      (∫ y, field d r (slice u i y)) r := by
  let F := fun (t : ℝ) y => ∫ x, attraction (t • d) (slice u i y) x
  let G := fun (t : ℝ) y => field d t (slice u i y)
  have hf (t) : Integrable (F t) := hu.pfinite i _
  have hm : AEStronglyMeasurable (G r) volume := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (f := fun t y => t⁻¹ • (F (r+t) y - F r y))
    · intro t
      exact (((hf (r+t)).sub' (hf r)).smul t⁻¹).aestronglyMeasurable
    filter_upwards [hu.regular i] with y hy
    exact (attraction_deriv hy hd r).tendsto_slope_zero
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (s := univ) univ_mem (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    (hf r) hm _ ((hu.kfinite i).const_mul 4)
  · filter_upwards [hu.regular i] with y hy
    exact fun t _ => attraction_deriv hy hd t
  · filter_upwards [hu.regular i] with y hy
    exact fun t _ => norm_field hy hd t

theorem total_field (hu : Trial s u) (hd : ‖d‖ = 1) (r : ℝ) :
    HasDerivAt (totalPotential u d) (totalField u d r) r :=
  HasDerivAt.fun_sum (A := fun i t => ∫ y, ∫ x, attraction (t • d) (slice u i y) x)
    (fun i _ => (electron_field hu hd r i).2)

end ShapeAnalysis.Schrodinger
