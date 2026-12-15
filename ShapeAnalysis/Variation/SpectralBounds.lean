import ShapeAnalysis.Spectrum.Isolation

/-! Quadratic control of an isolated level by the energy of its fixed mode. -/
noncomputable section
open Set SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo

/-- A relative gap at both ends of the isolating window. -/
structure RelativeGap (l a b κ : ℝ) : Prop where
  pos : 0 < κ
  small : κ ≤ 1
  low : (1+κ)*a ≤ (1-κ)*l
  high : (1+κ)*l ≤ (1-κ)*b

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : H →L[ℝ] H} {ε κ : ℝ}

/-- A uniform bound on the change of the gradient inner product. -/
def EnergyChange (F : H →L[ℝ] H) (ε : ℝ) : Prop :=
  ∀ x y, |inner ℝ (F x) (F y) - inner ℝ x y| ≤ ε * ‖x‖ * ‖y‖

private theorem cross_bound {s p q r c : ℝ} (hκ : 0 < κ) (he : 2*ε ≤ κ)
    (hs : |s| ≤ ε * p * r)
    (hq : 0 ≤ q) :
    ε * r^2 + 2*c*s + ε*q ≤ κ * (r^2+q) + (2*p^2*ε^2/κ)*c^2 := by
  have ht : c*s ≤ |c| * (ε*p*r) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have hy : 2*|c| *(ε*p*r) ≤ κ/2*r^2 + (2*p^2*ε^2/κ)*c^2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_le_iff_le_add',
      le_div_iff₀ hκ]
    have h := sq_nonneg (κ*r-2*|c| *ε*p)
    rw [sub_sq,mul_pow (2*|c| *ε) p,mul_pow (2*|c|) ε,mul_pow 2 |c|,sq_abs] at h
    linarith only [h]
  linarith only [ht,hy,mul_le_mul_of_nonneg_right he (sq_nonneg r),
    mul_le_mul_of_nonneg_right he hq, mul_nonneg hκ.le hq]

theorem EnergyChange.deviation (h : EnergyChange F ε) (hκ : 0 < κ) (he : 2*ε ≤ κ)
    {g w : H} (ho : inner ℝ g w = 0) (c m : ℝ) :
    |‖F (c • g + w)‖^2 - ‖F g‖^2 * (c^2+m^2) - (‖w‖^2 - ‖g‖^2*m^2)| ≤
      κ * (‖w‖^2 + ‖g‖^2*m^2) + (2*‖g‖^2*ε^2/κ)*(c^2+m^2) := by
  have hg := h g g
  have hw := h w w
  have hc := h g w
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,mul_assoc,← sq] at hg hw
  rw [ho,sub_zero] at hc
  have hi := cross_bound (c := c) hκ he hc
    (show 0 ≤ ‖g‖^2*m^2 by positivity)
  have hj := cross_bound (c := -c) hκ he hc
    (show 0 ≤ ‖g‖^2*m^2 by positivity)
  have hn : 0 ≤ (2*‖g‖^2*ε^2/κ)*m^2 := by positivity
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp hg).1 (sq_nonneg m)
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp hg).2 (sq_nonneg m)
  rw [map_add,map_smul,norm_add_sq_real,norm_smul,real_inner_smul_left,mul_pow,
    Real.norm_eq_abs,sq_abs]
  exact abs_le.mpr ⟨by linarith only [hj,hn,hu,(abs_le.mp hw).1],
    by linarith only [hi,hn,hl,(abs_le.mp hw).2]⟩

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b : ℝ} {u : zeroGraph Ω} {K : EuclideanGradL2 Ω →L[ℝ] EuclideanGradL2 Ω}

private theorem mode_deviation (hu : UnitMode Ω k u)
    (h : EnergyChange K ε) (hκ : 0 < κ) (he : 2*ε ≤ κ)
    {w : zeroGraph Ω} (ho : inner ℝ (valueZero Ω u) (valueZero Ω w) = 0) (c : ℝ) :
    |‖K (gradZero Ω (c • u + w))‖^2 -
      ‖K (gradZero Ω u)‖^2 * ‖valueZero Ω (c • u + w)‖^2 -
      (‖gradZero Ω w‖^2 - level Ω k * ‖valueZero Ω w‖^2)| ≤
      κ * (‖gradZero Ω w‖^2 + level Ω k * ‖valueZero Ω w‖^2) +
        (2*level Ω k*ε^2/κ)*‖valueZero Ω (c • u + w)‖^2 := by
  have hg : inner ℝ (gradZero Ω u) (gradZero Ω w) = 0 := by
    rw [hu.equation,ho,mul_zero]
  have hm : ‖valueZero Ω (c • u + w)‖^2 = c^2 + ‖valueZero Ω w‖^2 := by
    rw [map_add,map_smul,norm_add_sq_real,norm_smul,hu.unit,mul_one,Real.norm_eq_abs,
      sq_abs,real_inner_smul_left,ho,mul_zero,mul_zero,add_zero]
  rw [hm,map_add,map_smul,← hu.energy]
  exact h.deviation hκ he hg _ _

variable (iso : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u)
  (gap : RelativeGap (level Ω k) a b κ) (h : EnergyChange K ε) (he : 2*ε ≤ κ)
include iso hu gap h he

private theorem trial_upper {x : zeroGraph Ω}
    (hx : x ∈ (compactProblem Ω).spectralBand (Iic b)) :
    ‖K (gradZero Ω x)‖^2 ≤
      (‖K (gradZero Ω u)‖^2 + 2*level Ω k*ε^2/κ) * ‖valueZero Ω x‖^2 := by
  obtain ⟨c,w,rfl,ho,hw⟩ := iso.low_split hu hx
  have hd := (abs_le.mp (mode_deviation hu h gap.pos he ho c)).2
  have hs := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+κ by linarith [gap.pos])
  linarith only [hd,hs,mul_le_mul_of_nonneg_right gap.low (sq_nonneg ‖valueZero Ω w‖)]

private theorem trial_lower {x : zeroGraph Ω}
    (hx : valueZero Ω x ∈ ((compactProblem Ω).massBand a)ᗮ) :
    (‖K (gradZero Ω u)‖^2 - 2*level Ω k*ε^2/κ) * ‖valueZero Ω x‖^2 ≤
      ‖K (gradZero Ω x)‖^2 := by
  obtain ⟨c,w,rfl,ho,hw⟩ := iso.high_split hu hx
  have hd := (abs_le.mp (mode_deviation hu h gap.pos he ho c)).1
  have hs := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr gap.small)
  linarith only [hd,hs,mul_le_mul_of_nonneg_right gap.high (sq_nonneg ‖valueZero Ω w‖)]

/-- Quantitative comparison at any isolated rank. The transfer is required
only at the level of quotients, so normalization factors may cancel. -/
theorem IsolatedLevel.energy_bound (T : zeroGraph Ω ≃ₗ[ℝ] zeroGraph D)
    (ht : ∀ x, variationalRayleighQuotient (problem D) (T x) =
      ‖K (gradZero Ω x)‖^2 / ‖valueZero Ω x‖^2) :
    |level D k - ‖K (gradZero Ω u)‖^2| ≤ 2*level Ω k*ε^2/κ := by
  let P := compactProblem Ω
  let _ := P.band_finite_le b
  let _ := P.massBand_finite a
  have hp (x) (hx : x ≠ 0) : 0 < ‖valueZero Ω x‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      ((map_ne_zero_iff _ (Pullback.value_injective Ω)).mpr hx))
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    apply upper_of_injection D (T.toLinearMap.comp (P.spectralBand (Iic b)).subtype)
      (T.injective.comp (P.spectralBand (Iic b)).subtype_injective) iso.through
    intro x hx
    change variationalRayleighQuotient (problem D) (T x.val) ≤ _
    rw [ht,div_le_iff₀ (hp _ (fun e => hx (Subtype.ext e)))]
    exact trial_upper iso hu gap h he x.property
  · obtain ⟨L,hL⟩ := attained D k
    let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
    let f := T.symm.toLinearMap.comp L.carrier.subtype
    let g := (P.massBand a).orthogonalProjectionOnto.toLinearMap.comp
      ((valueZero Ω).toLinearMap.comp f)
    have hd : Module.finrank ℝ (P.massBand a) < Module.finrank ℝ L.carrier := by
      rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin,Cluster.mass_dimension]
      exact lt_of_lt_of_eq (Nat.lt_succ_self _) iso.before
    obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff _).mp
      (LinearMap.ker_ne_bot_of_finrank_lt (f := g) hd)
    have ho : valueZero Ω (f x) ∈ (P.massBand a)ᗮ :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx
    have hi : Function.Injective f := T.symm.injective.comp L.carrier.subtype_injective
    have hq := (le_div_iff₀ (hp _ ((map_ne_zero_iff f hi).mpr hn))).mpr
      (trial_lower iso hu gap h he ho)
    rw [← ht,show T (f x) = x.val from T.apply_symm_apply x.val] at hq
    linarith only [hq,hL x hn]

end ShapeAnalysis.SpecGeo
