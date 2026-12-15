import ShapeAnalysis.Inverse.RecoveryOn
import ShapeAnalysis.Inverse.RatioJacobian
import ShapeAnalysis.Variation.LevelBounds

/-! Secant bounds on ratios, with a uniform positive lower bound on the denominator. -/
noncomputable section
open Set SpectralGeometry
namespace ShapeAnalysis

private theorem quotient_error {a b A B v w d δ t p q ε : ℝ}
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : 0 ≤ δ) (hs : δ < 1) (hr : 2*δ ≤ t*(1-δ))
    (hc : p+(1+t)*q+2*δ+2*(δ+t) ≤ ε*(1-δ))
    (ha : |a-A-v| ≤ p*d) (hb : |b-B-w| ≤ q*d)
    (hx : |b-1| ≤ δ) (hy : |A-1| ≤ δ) (hz : |B-1| ≤ δ)
    (hv : |v| ≤ 2*d) (hw : |w| ≤ 2*d) :
    |a/b - A/B - (v-w)| ≤ ε*d := by
  have hb' : 1-δ ≤ b := by linarith [(abs_le.mp hx).1]
  have hB : 1-δ ≤ B := by linarith [(abs_le.mp hz).1]
  have hpos := sub_pos.mpr hs
  have hbp := hpos.trans_le hb'
  have hBp := hpos.trans_le hB
  have hR : |A/B-1| ≤ t := by
    rw [div_sub_one hBp.ne',abs_div,abs_of_pos hBp,div_le_iff₀ hBp]
    refine le_trans ?_ (hr.trans (mul_le_mul_of_nonneg_left hB ht))
    rw [show A-B = (A-1)-(B-1) by ring,two_mul]
    exact (abs_sub _ _).trans (add_le_add hy hz)
  have hmag : |A/B| ≤ 1+t := by
    have h := abs_le.mp hR
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hsub : |b-A/B| ≤ δ+t := by
    rw [show b-A/B = (b-1)-(A/B-1) by ring]
    exact (abs_sub _ _).trans (add_le_add hx hR)
  have hq' : |A/B*(b-B-w)| ≤ (1+t)*(q*d) := by
    rw [abs_mul]
    exact mul_le_mul hmag hb (abs_nonneg _) (by positivity)
  have hv' : |(1-b)*v| ≤ δ*(2*d) := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul hx hv (abs_nonneg _) hl
  have hw' : |(b-A/B)*w| ≤ (δ+t)*(2*d) := by
    rw [abs_mul]
    exact mul_le_mul hsub hw (abs_nonneg _) (by positivity)
  have he : 0 ≤ ε := by
    apply nonneg_of_mul_nonneg_left _ hpos
    exact (by positivity : 0 ≤ p+(1+t)*q+2*δ+2*(δ+t)).trans hc
  apply le_of_mul_le_mul_left _ hbp
  rw [← show |b| * |a/b-A/B-(v-w)| = b*|a/b-A/B-(v-w)| by rw [abs_of_pos hbp],← abs_mul]
  rw [show b*(a/b-A/B-(v-w)) = (a-A-v) - A/B*(b-B-w) + (1-b)*v + (b-A/B)*w by
    field_simp
    ring]
  have hh := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add ha hq')) hv')) hw')
  apply hh.trans
  have hk := mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left hb' he)) hd
  linarith only [hk]

namespace Triangle
variable {T : Triangle} {k : SpectralIndex} {r C D δ t ε : ℝ}

/-- The normalized levels equal one at the center. -/
structure LevelEstimate (T : Triangle) (k : SpectralIndex) (r C : ℝ) : Prop where
  control : QuadraticControl (T.relativeLevel k) (T.levelRate k) r C
  rate : ∀ v, |T.levelRate k v| ≤ 2 * ‖v‖

theorem LevelEstimate.of_gap {a b κ : ℝ} (h : ChartGap T k r a b κ)
    (hc : (8+72/κ)*((1-2*r)⁻¹)^4 ≤ C) : LevelEstimate T k r C :=
  ⟨h.control hc,h.rate⟩

theorem LevelEstimate.near (h : LevelEstimate T k r C) {x : Plane} (hx : ‖x‖ ≤ r) :
    |T.relativeLevel k x - 1| ≤ 2*r + C*r^2 := by
  have he := h.control.center x (by linarith [h.control.radius])
  rw [relativeLevel_zero] at he
  have hb := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) h.control.nonneg)
  rw [show T.relativeLevel k x - 1 =
    T.levelRate k x + (T.relativeLevel k x - 1 - T.levelRate k x) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((h.rate x).trans (by gcongr)) hb)

def normalizedRatios (T : Triangle) (z : Plane) : ℝ × ℝ :=
  (T.relativeLevel 2 z / T.relativeLevel 1 z, T.relativeLevel 3 z / T.relativeLevel 1 z)

def logLinear (T : Triangle) : Plane →L[ℝ] ℝ × ℝ :=
  (T.levelRate 2 - T.levelRate 1).prod (T.levelRate 3 - T.levelRate 1)

theorem quotient_secant (h₁ : LevelEstimate T 1 r D) (hk : LevelEstimate T k r C)
    (hl : 0 ≤ δ) (hs : δ < 1) (ht : 0 ≤ t) (hr : 2*δ ≤ t*(1-δ))
    (hd : 2*r + D*r^2 ≤ δ) (hc : 2*r + C*r^2 ≤ δ)
    (he : 5*C*r + (1+t)*(5*D*r) + 2*δ + 2*(δ+t) ≤ ε*(1-δ))
    {x y : Plane} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |T.relativeLevel k x / T.relativeLevel 1 x - T.relativeLevel k y / T.relativeLevel 1 y -
      (T.levelRate k (x-y) - T.levelRate 1 (x-y))| ≤ ε*‖x-y‖ := by
  have hp := h₁.control.radius
  have hq := h₁.control.nonneg
  have hp' := hk.control.nonneg
  exact quotient_error (norm_nonneg _) ht (by positivity) (by positivity) hl hs hr he
    (hk.control.secant hx hy) (h₁.control.secant hx hy) ((h₁.near hx).trans hd)
    ((hk.near hy).trans hc) ((h₁.near hy).trans hd) (hk.rate _) (h₁.rate _)

theorem normalized_recovery {K m : ℝ}
    (h₁ : LevelEstimate T 1 r D) (h₂ : LevelEstimate T 2 r C) (h₃ : LevelEstimate T 3 r C)
    (hinv : ∀ v, ‖v‖ ≤ K * ‖T.logLinear v‖)
    (h : 0 ≤ δ ∧ δ < 1 ∧ 0 ≤ t ∧ 2*δ ≤ t*(1-δ) ∧ 2*r+D*r^2 ≤ δ ∧ 2*r+C*r^2 ≤ δ ∧
      5*C*r + (1+t)*(5*D*r) + 2*δ + 2*(δ+t) ≤ ε*(1-δ) ∧
      0 < K ∧ 0 < m ∧ 0 ≤ ε ∧ m+ε ≤ K⁻¹) :
    RecoveryOn T.normalizedRatios r m := by
  obtain ⟨hl,hs,ht,hr,hd,hc,he,hK,hm,hε,hk⟩ := h
  apply recoveryOn_of_approx (by simp [Plane,Module.finrank_prod])
    h₁.control.radius hm hK hε hk hinv
  intro x y hx hy
  rw [Prod.norm_def]
  exact max_le (quotient_secant h₁ h₂ hl hs ht hr hd hc he hx hy)
    (quotient_secant h₁ h₃ hl hs ht hr hd hc he hx hy)

private theorem scale_dist {c u : ℝ} (hp : 0 < c) (hu : c ≤ u) (a b : ℝ) :
    c * dist (a/u) (b/u) ≤ dist a b := by
  have h := hp.trans_le hu
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos h,Real.dist_eq]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ |a-b|/u)).trans_eq
    (mul_div_cancel₀ _ h.ne')

theorem ratio_recovery {m c M : ℝ} (h : RecoveryOn T.normalizedRatios r m)
    (hc : 0 < c) (h₂ : c ≤ T.ratios.1) (h₃ : c ≤ T.ratios.2)
    (hM : 0 < M) (hm : M ≤ c*m) : RecoveryOn T.ratioMap r M := by
  let B := fun x : ℝ × ℝ => (x.1 / T.ratios.1, x.2 / T.ratios.2)
  apply h.rescale B _ hc hM hm
  · intro x y
    simp only [B,Prod.dist_eq,mul_max_of_nonneg _ _ hc.le]
    exact max_le_max (scale_dist hc h₂ _ _) (scale_dist hc h₃ _ _)
  · intro x
    simp only [B,ratioMap,ratios,normalizedRatios,relativeLevel]
    exact Prod.ext (by simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm])
      (by simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm])
  · intro x y he
    exact Prod.ext ((div_left_inj' (hc.trans_le h₂).ne').mp (congrArg Prod.fst he))
      ((div_left_inj' (hc.trans_le h₃).ne').mp (congrArg Prod.snd he))

end Triangle
end ShapeAnalysis
