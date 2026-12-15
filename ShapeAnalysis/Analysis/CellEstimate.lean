import ShapeAnalysis.Numerics.FEM.Moments

/-! An elementary diameter bound for approximation by cell averages. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM.Cell

def segmentPoint (x y : Plane) (t : ℝ) := (1-t) • x + t • y
def mid (x y : Plane) := segmentPoint x y (1/2)

theorem segment_bound {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {h : ℝ} (x y : Plane)
    (hd : ‖y-x‖ ≤ h) :
    (f (mid x y)-f x)^2 ≤ (h^2/2) *
      ∫ t in (0:ℝ)..(1/2), ‖fderiv ℝ f (segmentPoint x y t)‖^2 := by
  let p := segmentPoint x y
  let d := f (mid x y) - f x
  let g := fun t => fderiv ℝ f (p t) (y-x)
  have hp : Continuous p := by unfold p segmentPoint; fun_prop
  have hc := (hf.continuous_fderiv (by simp)).comp hp
  have hg : Continuous g := hc.clm_apply continuous_const
  have hd' (t) : HasDerivAt p (y-x) t := by
    have e := (((hasDerivAt_id' t).const_sub 1).smul_const x).add ((hasDerivAt_id' t).smul_const y)
    rw [neg_smul,one_smul,one_smul,neg_add_eq_sub] at e
    exact e
  have ht : (∫ t in (0:ℝ)..(1/2), g t) = d := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ p)
      (fun t _ => ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd' t)))
      (hg.intervalIntegrable _ _)]
    simp [d,p,mid,segmentPoint]
  have ha : IntervalIntegrable (fun t => 4*d*g t) volume 0 (1/2) :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have he : (∫ t in (0:ℝ)..(1/2), 4*d*g t - 4*d^2) ≤
      ∫ t in (0:ℝ)..(1/2), h^2*‖fderiv ℝ f (p t)‖^2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (ha.sub intervalIntegrable_const) ((continuous_const.mul (hc.norm.pow 2)).intervalIntegrable _ _)
    intro t _
    have hb : ‖g t‖ ≤ ‖fderiv ℝ f (p t)‖ * h :=
      ((fderiv ℝ f (p t)).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at hh
    change 4*d*g t - 4*d^2 ≤ h^2*‖fderiv ℝ f (p t)‖^2
    nlinarith only [hh,sq_nonneg (g t-2*d)]
  rw [intervalIntegral.integral_sub ha intervalIntegrable_const,intervalIntegral.integral_const_mul,
    ht,intervalIntegral.integral_const, smul_eq_mul,intervalIntegral.integral_const_mul] at he
  change d^2 ≤ (h^2/2) * ∫ t in (0:ℝ)..(1/2), ‖fderiv ℝ f (p t)‖^2
  linarith

variable {Ω : EuclideanDomain 2}

theorem scaled_integral (hc : Convex ℝ (Ω.carrier : Set Plane))
    {g : Plane → ℝ} (hg : Continuous g) (hpos : ∀ x, 0 ≤ g x)
    (y) (hy : y ∈ (Ω.carrier : Set Plane)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (∫ x, g (segmentPoint x y t) ∂Ω.measure) ≤
      ((1-t)^2)⁻¹ * ∫ x, g x ∂Ω.measure := by
  let U := (Ω.carrier : Set Plane)
  let F := U.indicator g
  have hu := Ω.carrier.isOpen.measurableSet
  have hi : Integrable F volume := (integrable_indicator_iff hu).mpr (int_cont Ω hg)
  have hp : 0 < 1-t := by linarith [ht.2]
  have he : (∫ x, g (segmentPoint x y t) ∂Ω.measure) =
      ∫ x in U, F (segmentPoint x y t) := by
    apply setIntegral_congr_fun hu
    intro x hx
    exact (indicator_of_mem (hc hx hy hp.le ht.1 (by ring)) g).symm
  have hi' : Integrable (fun x => F (segmentPoint x y t)) volume :=
    (integrable_comp_smul_iff volume (fun x => F (x+t • y)) hp.ne').mpr
      (((measurePreserving_add_right volume (t • y)).integrable_comp hi.aestronglyMeasurable).mpr hi)
  rw [he]
  refine (setIntegral_le_integral hi' (Filter.Eventually.of_forall fun x =>
    indicator_nonneg (fun z _ => hpos z) _)).trans_eq ?_
  rw [show (∫ x, F (segmentPoint x y t)) = _ from Measure.integral_comp_smul_of_nonneg volume
    (fun x => F (x+t • y)) (1-t) (hR := hp.le),integral_add_right_eq_self,smul_eq_mul]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim,show (∫ x, F x) = ∫ x, g x ∂Ω.measure from integral_indicator hu]

private theorem half_integral (hc : Convex ℝ (Ω.carrier : Set Plane))
    {g : Plane → ℝ} (hg : Continuous g) (hpos : ∀ x, 0 ≤ g x)
    (y) (hy : y ∈ (Ω.carrier : Set Plane)) :
    (∫ x, ∫ t in (0:ℝ)..(1/2), g (segmentPoint x y t) ∂volume ∂Ω.measure) ≤
      ∫ x, g x ∂Ω.measure := by
  let A := Ioc (0:ℝ) (1/2)
  have hd : Integrable (Function.uncurry fun x t => g (segmentPoint x y t))
      (Ω.measure.prod (volume.restrict A)) := by
    rw [EuclideanDomain.measure,Measure.prod_restrict]
    have h : Continuous (Function.uncurry fun x t => g (segmentPoint x y t)) := by
      unfold Function.uncurry segmentPoint
      fun_prop
    exact (h.continuousOn.integrableOn_compact
      (Ω.isBounded_carrier.isCompact_closure.prod isCompact_Icc)).mono_set
        (Set.prod_mono subset_closure Ioc_subset_Icc_self)
  have hb : (0:ℝ) ≤ 1/2 := by norm_num
  have hi : IntervalIntegrable (fun t : ℝ => ((1-t)^2)⁻¹) volume 0 (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn.inv₀
      fun t ht => pow_ne_zero _ (by change (1:ℝ)-t ≠ 0; linarith [ht.2])
  have he : (∫ t in (0:ℝ)..(1/2), ((1-t)^2)⁻¹) = 1 := by
    have der (t : ℝ) (ht : t ∈ uIcc (0:ℝ) (1/2)) :
        HasDerivAt (fun s => (1-s)⁻¹) (((1-t)^2)⁻¹) t := by
      rw [uIcc_of_le hb] at ht
      simpa [Function.comp_def] using (hasDerivAt_inv (show (1:ℝ)-t ≠ 0 by linarith [ht.2])).comp t
        ((hasDerivAt_id' t).const_sub 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der hi]
    norm_num
  simp_rw [intervalIntegral.integral_of_le hb]
  rw [integral_integral_swap hd]
  let E := ∫ x, g x ∂Ω.measure
  trans ∫ t in A, ((1-t)^2)⁻¹ * E
  · have hi' : IntegrableOn (fun t : ℝ => ((1-t)^2)⁻¹) A := hi.1
    refine integral_mono_ae hd.integral_prod_right (hi'.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact scaled_integral hc hg hpos y hy t (Ioc_subset_Icc_self ht)
  rw [integral_mul_const,← intervalIntegral.integral_of_le hb,he,one_mul]

theorem mid_estimate (hc : Convex ℝ (Ω.carrier : Set Plane))
    {h : ℝ} (hd : ∀ x ∈ (Ω.carrier : Set Plane), ∀ y ∈ (Ω.carrier : Set Plane), ‖y-x‖ ≤ h)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (y) (hy : y ∈ (Ω.carrier : Set Plane)) :
    (∫ x, (f (mid x y) - f x)^2 ∂Ω.measure) ≤
      (h^2/2) * ∫ x, ‖fderiv ℝ f x‖^2 ∂Ω.measure := by
  have hg : Continuous (fun x => ‖fderiv ℝ f x‖^2) :=
    (hf.continuous_fderiv (by simp)).norm.pow 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (half_integral hc hg (fun x => sq_nonneg _) y hy) (by positivity : 0 ≤ h^2/2))
  rw [← integral_const_mul]
  have hp : Continuous (fun x => (f (mid x y)-f x)^2) := by
    unfold mid segmentPoint
    have := hf.continuous
    fun_prop
  have hi : Continuous (fun x => (h^2/2)*(∫ t in (0:ℝ)..(1/2),
      ‖fderiv ℝ f (segmentPoint x y t)‖^2)) := by
    apply continuous_const.mul
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_const
    have := hf.continuous_fderiv (by simp)
    unfold Function.uncurry segmentPoint
    fun_prop
  refine integral_mono_ae (int_cont Ω hp) (int_cont Ω hi) ?_
  filter_upwards [ae_inside Ω] with x hx
  exact segment_bound hf x y (hd x hx y hy)

end ShapeAnalysis.FEM.Cell
