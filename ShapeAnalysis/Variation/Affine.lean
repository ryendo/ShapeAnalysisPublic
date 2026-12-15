import ShapeAnalysis.Analysis.AffineEnergy
import ShapeAnalysis.Variation.SpectralBounds

/-! Differentiating numbered Dirichlet eigenvalues under affine changes of domain. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
section Inverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B K : H →L[ℝ] H} {r : ℝ}
  (inv : ∀ x, K x + B (K x) = x) (hb : ‖B‖ ≤ r) (hr : r ≤ 1/2)
include inv hb hr

private theorem inv_bounds (x : H) : ‖K x‖ ≤ 2 * ‖x‖ ∧ ‖K x - x‖ ≤ 2*r*‖x‖ := by
  have he : K x - x = - B (K x) := by linear_combination (norm := abel) inv x
  have hi := (B.le_opNorm (K x)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hh := norm_le_norm_sub_add (K x) x
  rw [he,norm_neg] at hh ⊢
  have hu : ‖K x‖ ≤ 2 * ‖x‖ := by
    linarith only [hi,hh,mul_le_mul_of_nonneg_right hr (norm_nonneg (K x))]
  exact ⟨hu,hi.trans ((mul_le_mul_of_nonneg_left hu ((norm_nonneg B).trans hb)).trans_eq
    (by ring))⟩

private theorem inv_change : EnergyChange K (6*r) := by
  intro x y
  have hn := (norm_nonneg B).trans hb
  have hx := inv_bounds inv hb hr x
  have hy := inv_bounds inv hb hr y
  rw [show inner ℝ (K x) (K y) - inner ℝ x y =
    inner ℝ (K x-x) (K y) + inner ℝ x (K y-y) by rw [inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hx.2 hy.1 (norm_nonneg _) (by positivity)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy.2 (norm_nonneg x)))).trans_eq
      (by ring))

private theorem inv_expansion (x : H) :
    |‖K x‖^2 - ‖x‖^2 + 2 * inner ℝ (B x) x| ≤ 8 * r^2 * ‖x‖^2 := by
  have hn := (norm_nonneg B).trans hb
  have h := (inv_bounds inv hb hr x).2
  have hd : K x - x + B x = -(B (K x - x)) := by
    rw [map_sub,← sub_eq_zero]
    linear_combination (norm := abel) inv x
  have h₁ := (B.le_opNorm (K x-x)).trans (mul_le_mul hb h (norm_nonneg _) hn)
  have h₂ := (abs_real_inner_le_norm (B (K x-x)) x).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have he : ‖K x‖^2 - ‖x‖^2 + 2 * inner ℝ (B x) x =
      ‖K x-x‖^2 + 2 * inner ℝ (K x-x + B x) x := by
    rw [norm_sub_sq_real,inner_add_left,inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  rw [he,hd,inner_neg_left]
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₂).2,sq_nonneg ‖K x-x‖,h₃],
    by linarith only [(abs_le.mp h₂).1,h₃]⟩

end Inverse

open ShapeAnalysis.SpecGeo.Pullback
variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ : ℝ} {u : zeroGraph Ω}

/-- Velocity gradient of the forward map. Translation has zero cost. -/
def affineRate (u : zeroGraph Ω) (A : Euc d →L[ℝ] Euc d) : ℝ :=
  -(2 * inner ℝ (action Ω A (gradZero Ω u)) (gradZero Ω u))

theorem affineRate_smul (t : ℝ) (A : Euc d →L[ℝ] Euc d) :
    affineRate u (t • A) = t * affineRate u A := by
  rw [affineRate,action_smul,smul_apply,real_inner_smul_left,affineRate]
  ring

theorem affineRate_bound (u : zeroGraph Ω) (A : Euc d →L[ℝ] Euc d) :
    |affineRate u A| ≤ 2 * ‖A‖ * ‖gradZero Ω u‖^2 := by
  rw [affineRate,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := ((action Ω A).le_opNorm (gradZero Ω u)).trans
    (mul_le_mul_of_nonneg_right (action_bound Ω A) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The derivative as a continuous linear functional of the velocity gradient. -/
def affineDifferential (u : zeroGraph Ω) : (Euc d →L[ℝ] Euc d) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := affineRate u
      map_add' := by
        intro A B
        simp only [affineRate, action_add, add_apply, inner_add_left]
        ring
      map_smul' := fun t A => affineRate_smul t A }
    (2*‖gradZero Ω u‖^2) (by
      intro A
      change ‖affineRate u A‖ ≤ _
      rw [Real.norm_eq_abs,mul_right_comm]
      exact affineRate_bound u A)

@[simp] theorem affineDifferential_apply (A : Euc d →L[ℝ] Euc d) :
    affineDifferential u A = affineRate u A := rfl

variable (iso : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u)
  (gap : RelativeGap (level Ω k) a b κ)
include iso hu gap

/-- Explicit two-sided remainder for the actual moving domain, including
higher simple levels. No moving eigenvector is chosen. -/
theorem IsolatedLevel.affine_expansion (e : Euc d ≃ᴬ[ℝ] Euc d)
    (he : e '' (Ω.carrier : Set (Euc d)) = D.carrier)
    {A : Euc d →L[ℝ] Euc d} (hl : linear e = ContinuousLinearMap.id ℝ _ + A)
    (hr : 12 * ‖A‖ ≤ κ) :
    |level D k - level Ω k - affineRate u A| ≤
      (8 + 72/κ) * level Ω k * ‖A‖^2 := by
  have hd : e.symm ⁻¹' (Ω.carrier : Set (Euc d)) = D.carrier := by
    rw [← he]
    ext x
    exact ⟨fun hx => ⟨_,hx,e.apply_symm_apply x⟩,by
      rintro ⟨x,hx,rfl⟩
      simpa using hx⟩
  obtain ⟨T,hT⟩ := transport e.symm hd
  let K := action Ω (linear e.symm)
  have hi (x) : K x + action Ω A (K x) = x := by
    have h : (linear e.symm).comp (linear e) = ContinuousLinearMap.id ℝ _ := by
      ext1 v
      exact e.toAffineEquiv.linear.symm_apply_apply v
    have h' := action_comp Ω (linear e.symm) (linear e) x
    rw [h, hl, action_id, action_add,add_apply,action_id] at h'
    exact h'.symm
  have hn : ‖A‖ ≤ 1/2 := by linarith [gap.small]
  have hp := action_bound Ω A
  have hu' := iso.energy_bound hu gap (inv_change hi hp hn) (by linarith) T hT
  have hv := inv_expansion hi hp hn (gradZero Ω u)
  rw [hu.energy] at hv
  have hz := (abs_add_le _ _).trans (add_le_add hu' hv)
  rw [affineRate]
  refine le_trans (le_of_eq ?_) (hz.trans_eq ?_)
  · congr 1
    ring
  · ring

omit gap hu in
theorem IsolatedLevel.relative : ∃ c, RelativeGap (level Ω k) a b c := by
  let l := level Ω k
  have hp := (level_pos Ω k).trans iso.right
  let c := min 1 (min ((l-a)/(2*b)) ((b-l)/(2*b)))
  have hc : 0 < c :=
    lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr iso.left) (by positivity))
      (div_pos (sub_pos.mpr iso.right) (by positivity)))
  have hh : c ≤ min ((l-a)/(2*b)) ((b-l)/(2*b)) := min_le_right _ _
  refine ⟨c,hc,min_le_left _ _,?_,?_⟩
  · have ht : l+a ≤ 2*b := by unfold l; linarith [iso.left,iso.right]
    have hb := (mul_le_mul_of_nonneg_left ht hc.le).trans
      ((le_div_iff₀ (by positivity)).mp (hh.trans (min_le_left _ _)))
    unfold l at hb
    linarith only [hb]
  · have ht : l+b ≤ 2*b := by unfold l; linarith [iso.right]
    have hb := (mul_le_mul_of_nonneg_left ht hc.le).trans
      ((le_div_iff₀ (by positivity)).mp (hh.trans (min_le_right _ _)))
    unfold l at hb
    linarith only [hb]

omit gap in
/-- Fréchet differentiation at the identity. Only the local image and
linear part of the affine motion matter, so translations may vary freely. -/
theorem IsolatedLevel.affine_hasFDerivAt {f : (Euc d →L[ℝ] Euc d) → ℝ}
    (hf : ∀ᶠ A in 𝓝 (0 : Euc d →L[ℝ] Euc d),
      ∃ (D : EuclideanDomain d) (e : Euc d ≃ᴬ[ℝ] Euc d),
        e '' (Ω.carrier : Set (Euc d)) = D.carrier ∧
        linear e = ContinuousLinearMap.id ℝ _ + A ∧ f A = level D k) :
    HasFDerivAt f (affineDifferential u) 0 := by
  obtain ⟨c,hc⟩ := iso.relative
  let C := (8 + 72/c) * level Ω k
  have small : ∀ᶠ A in 𝓝 (0 : Euc d →L[ℝ] Euc d), 12 * ‖A‖ < c :=
    (show Continuous (fun A : Euc d →L[ℝ] Euc d => 12 * ‖A‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hc.pos))
  have h : ∀ᶠ A in 𝓝 (0 : Euc d →L[ℝ] Euc d),
      |f A - level Ω k - affineDifferential u A| ≤ C * ‖A‖^2 := by
    filter_upwards [hf,small] with A hA ha
    obtain ⟨D,e,he,hL,hr⟩ := hA
    rw [hr]
    exact iso.affine_expansion hu hc e he hL ha.le
  have h0 : f 0 = level Ω k := by simpa [-affineDifferential_apply,sub_eq_zero] using h.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have hε : ∀ᶠ A in 𝓝 (0 : Euc d →L[ℝ] Euc d), C * ‖A‖ < ε :=
    (show Continuous (fun A : Euc d →L[ℝ] Euc d => C * ‖A‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using he))
  filter_upwards [h,hε] with A hA hε'
  rw [zero_add,h0,Real.norm_eq_abs]
  refine hA.trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hε'.le (norm_nonneg _)

end ShapeAnalysis.SpecGeo
