import ShapeAnalysis.Variation.Response

/-! A cubic remainder and an interval certificate for the second derivative. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

namespace Motion
variable (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex)
  {s t : ℝ}
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {Ω A k} {u w : zeroGraph Ω}

/-- Constant for the absolute error in the second-order Taylor polynomial. -/
def cubicConstant (l r κ : ℝ) :=
  let L := speed l r / stability l κ
  (2 * speed l r * L^2 + 3*r^2*L) * (1+l)

variable (iso : IsolatedLevel Ω k a b) (gap : RelativeGap (level Ω k) a b κ)
  (hs : 6*|t| * ‖A‖ ≤ κ)
  (ht : 2 * speed (level Ω k) ‖A‖ * |t| ≤ stability (level Ω k) κ)
include iso gap hs ht

theorem cubic (hu : UnitMode Ω k u) (hw : Corrector A k u w) :
    |eigen Ω A k t - level Ω k - t*linearTerm Ω A u u - t^2*(curvature A u w/2)| ≤
      cubicConstant (level Ω k) ‖A‖ κ * |t|^3 := by
  obtain ⟨z,hz,hm,hn⟩ := nearby iso hu gap hs ht
  have he := corrector_bound iso hu gap hw
  have hl := level_pos Ω k
  have hc := stability_pos hl gap.pos
  have hp : 0 ≤ speed (level Ω k) ‖A‖ := by unfold speed; positivity
  have hh : ‖u‖^2 = 1 + level Ω k := by rw [Pullback.norm_sq,hu.energy,hu.unit,one_pow]
  rw [remainder_identity hu hw hz hm]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow]
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (defect_bound iso hu gap hs (z-u) w) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (quadratic_bound (A := A) u w) (by positivity)))
    (mul_le_mul_of_nonneg_left (quadratic_bound (A := A) (z-u) u) (by positivity))) ?_
  dsimp only [cubicConstant]
  rw [← hh]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hn
    (show 0 ≤ speed (level Ω k) ‖A‖ * |t| by positivity)) he (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ ‖A‖^2*‖u‖ by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg ‖A‖))
    (norm_nonneg u)
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg t))
    (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (abs_nonneg t) 3)))
    (mul_le_mul_of_nonneg_left h₃ (pow_nonneg (abs_nonneg t) 2))).trans_eq (by ring)

/-- No eigenfunction or derivative enclosure is needed to use the centered difference. -/
theorem centered (hp : 0 < t) :
    |(eigen Ω A k t - 2*level Ω k + eigen Ω A k (-t))/t^2 -
      deriv (deriv (eigen Ω A k)) 0| ≤ 2*cubicConstant (level Ω k) ‖A‖ κ*t := by
  obtain ⟨v,y,hv,hy,_,hd⟩ := second A iso
  have h₁ := cubic iso gap hs ht hv hy
  have h₂ := cubic iso gap (A := A) (t := -t) (by rwa [abs_neg]) (by rwa [abs_neg]) hv hy
  rw [abs_neg] at h₂
  rw [abs_of_pos hp] at h₁ h₂
  have hd' (x y : ℝ) : x/t^2 - y = (x-y*t^2)/t^2 := by field_simp
  rw [hd.deriv,hd', abs_div,
    abs_of_pos (by positivity : 0 < t^2),div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩

/-- Propagate outward rounding at all three points and the truncation error. -/
theorem second_interval (hp : 0 < t) {l u p q r s δ : ℝ}
    (h₀ : level Ω k ∈ Icc l u) (hplus : eigen Ω A k t ∈ Icc p q)
    (hminus : eigen Ω A k (-t) ∈ Icc r s) (hc : 2*cubicConstant (level Ω k) ‖A‖ κ*t ≤ δ) :
    deriv (deriv (eigen Ω A k)) 0 ∈
      Icc ((p-2*u+r)/t^2-δ) ((q-2*l+s)/t^2+δ) := by
  have h := abs_le.mp ((centered iso gap hs ht hp).trans hc)
  have hl : p-2*u+r ≤ eigen Ω A k t-2*level Ω k+eigen Ω A k (-t) := by
    linarith only [h₀.2,hplus.1,hminus.1]
  have hu : eigen Ω A k t-2*level Ω k+eigen Ω A k (-t) ≤ q-2*l+s := by
    linarith only [h₀.1,hplus.2,hminus.2]
  constructor
  · linarith only [h.2,div_le_div_of_nonneg_right hl (sq_nonneg t)]
  · linarith only [h.1,div_le_div_of_nonneg_right hu (sq_nonneg t)]

end Motion
end ShapeAnalysis.SpecGeo
