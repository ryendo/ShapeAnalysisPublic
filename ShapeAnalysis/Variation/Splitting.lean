import ShapeAnalysis.Variation.Motion

/-! Ordered one-sided derivatives and validated finite-step errors, at every multiplicity. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

namespace Motion
variable (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex)
  {s t : ℝ}

/-- Rayleigh quotient of the first variation on the reference eigenspace. -/
def rate (x : zeroGraph Ω) :=
  2 * inner ℝ (action Ω A (gradZero Ω x)) (gradZero Ω x) / ‖valueZero Ω x‖^2

def thresholds : Set ℝ := {r | ∃ S : TestPlane Ω k,
  ∀ x ∈ S.space, x ≠ (0 : zeroGraph Ω) → rate Ω A x ≤ r}

/-- The j-th eigenvalue of the restricted form in min-max notation,
where j counts from the first occurrence of the level. -/
def splitRate := sInf (thresholds Ω A k)

def splitConstant (κ : ℝ) := (1 + 18/κ) * level Ω k * ‖A‖^2

private theorem expansion {x : zeroGraph Ω} (hx : x ∈ modes Ω k) (hn : x ≠ 0) (t : ℝ) :
    quotientAt (transform Ω A t) x - (level Ω k + t * rate Ω A x) ∈
      Icc 0 (level Ω k * ‖A‖^2 * t^2) := by
  have he : quotientAt (transform Ω A t) x - (level Ω k + t * rate Ω A x) =
      t^2 * ‖action Ω A (gradZero Ω x)‖^2 / ‖valueZero Ω x‖^2 := by
    simp only [quotientAt, transform, add_apply, ContinuousLinearMap.id_apply,
      smul_apply,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,rate, mode_energy hx]
    rw [real_inner_comm]
    have hp := sq_pos_iff.mp (mass_pos hn)
    field_simp
    ring
  rw [he]
  refine ⟨by positivity,(div_le_iff₀ (mass_pos hn)).mpr ?_⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) (action_le Ω A (gradZero Ω x)) 2
  rw [mul_pow,mode_energy hx] at hh
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg t)).trans_eq (by ring)

variable {Ω A k}

/-- Two-sided error for the slope inferred from any sufficiently small positive step. -/
theorem splitting_error (gap : BlockGap Ω k a b κ) (ht : 0 < t)
    (hs : 6*t*‖A‖ ≤ κ) :
    |(eigen Ω A k t - level Ω k)/t - splitRate Ω A k| ≤ splitConstant Ω A k κ * t := by
  have hk := gap.pos
  have hl := level_pos Ω k
  have ha : |t| * ‖A‖ < 1 := by rw [abs_of_pos ht]; linarith [gap.small]
  obtain ⟨T,hT⟩ := transfer Ω A ha
  have h := change Ω A ha.le
  rw [abs_of_pos ht] at h
  have hc : 2*(3*(t*‖A‖)) ≤ κ := by linarith
  let C := splitConstant Ω A k κ
  let q := (eigen Ω A k t - level Ω k)/t
  let R := 2*level Ω k*(3*(t*‖A‖))^2/κ
  have hid : C*t*t = R + level Ω k * ‖A‖^2 * t^2 := by unfold C splitConstant R; ring
  have hq : q*t = eigen Ω A k t - level Ω k := div_mul_cancel₀ _ ht.ne'
  have low : q-C*t ∈ lowerBounds (thresholds Ω A k) := by
    rintro r ⟨S,hr⟩
    have hu : eigen Ω A k t ≤ (level Ω k + t*r + level Ω k*‖A‖^2*t^2) + R := by
      apply gap.compression_upper h hc T hT S
      intro x hx hn
      linarith only [(expansion Ω A k (S.inside hx) hn t).2,
        mul_le_mul_of_nonneg_left (hr x hx hn) ht.le]
    apply le_of_mul_le_mul_right _ ht
    linarith only [hu,hid,hq]
  obtain ⟨S,hS⟩ := gap.compression_lower h hc T hT (by positivity)
  have up : q+C*t ∈ thresholds Ω A k := by
    refine ⟨S,fun x hx hn => ?_⟩
    have hh : quotientAt (transform Ω A t) x ≤ eigen Ω A k t + R := hS x hx hn
    apply le_of_mul_le_mul_right _ ht
    linarith only [hh,hid,hq,(expansion Ω A k (S.inside hx) hn t).1,
      show 0 ≤ level Ω k * ‖A‖^2 * t^2 by positivity]
  have h₁ := le_csInf ⟨_,up⟩ low
  have h₂ := csInf_le ⟨_,low⟩ up
  change |q - sInf (thresholds Ω A k)| ≤ C*t
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h₁,h₂]

/-- No differentiability, choice of branch, or spectral data are inputs. -/
theorem splitting (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex) :
    HasDerivWithinAt (eigen Ω A k) (splitRate Ω A k) (Ioi 0) 0 := by
  obtain ⟨a,b,c,gap⟩ := blockGap_exists Ω k
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 6*t*‖A‖ < c :=
    (show Continuous (fun t : ℝ => 6*t*‖A‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using gap.pos))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, splitConstant Ω A k c*t < δ :=
    (show Continuous (fun t : ℝ => splitConstant Ω A k c*t) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [self_mem_nhdsWithin, h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds] with t ht hs he
  rw [Real.dist_eq,slope_def_field,eigen_zero,sub_zero]
  exact (splitting_error gap ht hs.le).trans_lt he

/-- Input enclosures may come from independent certified eigenvalue runs. -/
theorem split_interval (gap : BlockGap Ω k a b κ) (ht : 0 < t) (hs : 6*t*‖A‖ ≤ κ)
    {l u p q δ : ℝ} (h₀ : level Ω k ∈ Icc l u) (h₁ : eigen Ω A k t ∈ Icc p q)
    (hc : splitConstant Ω A k κ * t ≤ δ) :
    splitRate Ω A k ∈ Icc ((p-u)/t-δ) ((q-l)/t+δ) := by
  have h := abs_le.mp ((splitting_error gap ht hs).trans hc)
  constructor
  · linarith only [h.2,div_le_div_of_nonneg_right (sub_le_sub h₁.1 h₀.2) ht.le]
  · linarith only [h.1,div_le_div_of_nonneg_right (sub_le_sub h₁.2 h₀.1) ht.le]

end Motion
/-- Certify a separating window using only counts and scalar inequalities. -/
theorem BlockGap.of_counts (ha : a < level Ω k) (hb : level Ω k < b)
    (hl : (compactProblem Ω).countLE a = (compactProblem Ω).countLT (level Ω k))
    (hh : (compactProblem Ω).countLE b = (compactProblem Ω).countLE (level Ω k))
    (hg : RelativeGap (level Ω k) a b κ) : BlockGap Ω k a b κ := by
  let P := compactProblem Ω
  let _ := P.band_finite_le a
  let _ := P.band_finite_le b
  let _ := P.band_finite_lt (level Ω k)
  let _ := P.band_finite_le (level Ω k)
  refine ⟨hg,ha,?_,?_⟩
  · exact (Submodule.eq_of_le_of_finrank_le (P.band_mono (Iic_subset_Iio.mpr ha)) hl.ge).ge
  · have he := Submodule.eq_of_le_of_finrank_le
      (P.band_mono (Iic_subset_Iic.mpr hb.le)) hh.le
    have hs : P.massBand b ≤ P.massBand (level Ω k) := Submodule.map_mono he.ge
    intro x hx
    obtain ⟨r,hr,hh'⟩ := P.complement_gap b
    rw [← real_inner_self_eq_norm_sq (x := gradZero Ω x)]
    exact (mul_le_mul_of_nonneg_right hr.le (sq_nonneg _)).trans
      (hh' x (Submodule.orthogonal_le hs hx))

namespace Motion

/-- Reversing the direction interchanges positive and negative time. -/
theorem reverse (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex) :
    eigen Ω A k =ᶠ[𝓝 0] fun t => eigen Ω (-A) k (-t) := by
  filter_upwards [small A] with t ht
  have ha : |t| * ‖A‖ < 1 := by linarith
  have hb : |-t| * ‖-A‖ < 1 := by simpa using ha
  have hc : (domain Ω A t).carrier = (domain Ω (-A) (-t)).carrier := by
    ext x
    change x ∈ (domain Ω A t).carrier ↔ x ∈ (domain Ω (-A) (-t)).carrier
    rw [mem_domain Ω A ha,mem_domain Ω (-A) hb]
    simp
  have hd : domain Ω A t = domain Ω (-A) (-t) := by
    generalize domain Ω A t = U at *
    generalize domain Ω (-A) (-t) = V at *
    cases U; cases V; congr
  rw [eigen,eigen,hd]

theorem splitting_left (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex) :
    HasDerivWithinAt (eigen Ω A k) (-splitRate Ω (-A) k) (Iio 0) 0 := by
  have h : HasDerivWithinAt (eigen Ω (-A) k) (splitRate Ω (-A) k) (Ioi 0) (-0) := by
    simpa using splitting Ω (-A) k
  have hh : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Iio 0) 0 :=
    (hasDerivAt_id' (0:ℝ)).neg.hasDerivWithinAt
  have hd := HasDerivWithinAt.comp 0 h hh (fun x hx => show 0 < -x from neg_pos.mpr (show x < 0 from hx))
  rw [mul_neg_one] at hd
  exact hd.congr_of_eventuallyEq ((reverse Ω A k).filter_mono nhdsWithin_le_nhds)
    (reverse Ω A k).self_of_nhds

/-- Exact two-sided differentiability criterion, also valid at crossings. -/
theorem differentiable_iff (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex) :
    DifferentiableAt ℝ (eigen Ω A k) 0 ↔ splitRate Ω A k = -splitRate Ω (-A) k := by
  have hl := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (splitting_left Ω A k)
  have hr := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (splitting Ω A k)
  constructor
  · intro h
    have hd := hasDerivAt_iff_tendsto_slope_left_right.mp h.hasDerivAt
    exact (tendsto_nhds_unique hr hd.2).trans (tendsto_nhds_unique hd.1 hl)
  · intro h
    rw [← h] at hl
    exact (hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hl,hr⟩).differentiableAt

end Motion

end ShapeAnalysis.SpecGeo
