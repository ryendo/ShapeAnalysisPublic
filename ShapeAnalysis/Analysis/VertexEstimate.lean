import ShapeAnalysis.Analysis.CellEstimate

/-! Integrated Taylor remainders based at a vertex of a planar cell. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM.Cell

def remainder (f : Plane → ℝ) (a x : Plane) :=
  f a - f x - fderiv ℝ f x (a - x)

def curvature (f : Plane → ℝ) (x : Plane) :=
  ‖fderiv ℝ (fderiv ℝ f) x‖ ^ 2

variable {f : Plane → ℝ}

theorem curvature_continuous (hf : ContDiff ℝ ∞ f) : Continuous (curvature f) :=
  (((hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).norm.pow 2)

theorem remainder_continuous (hf : ContDiff ℝ ∞ f) (a : Plane) :
    Continuous (remainder f a) :=
  (continuous_const.sub hf.continuous).sub
    ((hf.continuous_fderiv (by simp)).clm_apply (continuous_const.sub continuous_id))

theorem remainder_ray (hf : ContDiff ℝ ∞ f) (a x : Plane) {h : ℝ} (hd : ‖x-a‖ ≤ h) :
    remainder f a x ^ 2 ≤ h^4 *
      ∫ t in (0:ℝ)..1, t^2 * curvature f (segmentPoint a x t) := by
  let p := segmentPoint a x
  let v := x - a
  let g := fun t : ℝ => t * fderiv ℝ (fderiv ℝ f) (p t) v v
  let d := remainder f a x
  have hp : Continuous p := by unfold p segmentPoint; fun_prop
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc := (hf'.continuous_fderiv (by simp)).comp hp
  have hg : Continuous g :=
    continuous_id.mul ((hc.clm_apply continuous_const).clm_apply continuous_const)
  have hd' (t) : HasDerivAt p v t := by
    have e := (((hasDerivAt_id' t).const_sub 1).smul_const a).add ((hasDerivAt_id' t).smul_const x)
    rw [neg_smul,one_smul,one_smul,neg_add_eq_sub] at e
    exact e
  have ht : (∫ t in (0:ℝ)..1, g t) = d := by
    let G := fun t => t * fderiv ℝ f (p t) v - f (p t)
    have hG (t : ℝ) : HasDerivAt G (g t) t := by
      have A := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd' t)
      have B := (hf'.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd' t)
      have e := ((hasDerivAt_id' t).mul (B.clm_apply (hasDerivAt_const t v))).sub A
      simpa [G,g,Function.comp_def] using! e
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
      (hg.intervalIntegrable _ _)]
    simp [G,p,d,remainder,v,segmentPoint,map_sub]
    ring
  have ha : IntervalIntegrable (fun t => 2*d*g t) volume 0 1 :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have he : (∫ t in (0:ℝ)..1, 2*d*g t - d^2) ≤
      ∫ t in (0:ℝ)..1, h^4 * (t^2 * curvature f (p t)) := by
    apply intervalIntegral.integral_mono_on zero_le_one (ha.sub intervalIntegrable_const)
      ((continuous_const.mul ((continuous_id.pow 2).mul
        ((curvature_continuous hf).comp hp))).intervalIntegrable _ _)
    intro t _
    let B := fderiv ℝ (fderiv ℝ f) (p t)
    have hb : ‖B v v‖ ≤ ‖B‖ * h^2 := by
      refine ((B v).le_opNorm v).trans ?_
      rw [sq,← mul_assoc]
      exact mul_le_mul ((B.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) hd (norm_nonneg _) (by
          exact mul_nonneg (norm_nonneg B) ((norm_nonneg (x-a)).trans hd))
    have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow,← pow_mul] at hh
    change 2*d*g t - d^2 ≤ h^4 * (t^2 * ‖B‖^2)
    refine le_trans (b := (g t)^2) (by nlinarith only [sq_nonneg (g t-d)]) ?_
    rw [show g t = t * B v v from rfl,mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg t)).trans_eq (by ring)
  rw [intervalIntegral.integral_sub ha intervalIntegrable_const, intervalIntegral.integral_const_mul,
    ht,intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at he
  change d^2 ≤ h^4 * ∫ t in (0:ℝ)..1, t^2 * curvature f (p t)
  linarith

variable {Ω : EuclideanDomain 2} {a : Plane}

private theorem weighted_ray (hg : Continuous (curvature f)) {t : ℝ} (ht : 0 < t)
    (hr : ∀ x ∈ (Ω.carrier : Set Plane), segmentPoint a x t ∈ (Ω.carrier : Set Plane)) :
    (∫ x, t^2 * curvature f (segmentPoint a x t) ∂Ω.measure) ≤
      ∫ x, curvature f x ∂Ω.measure := by
  let U := (Ω.carrier : Set Plane)
  let F := U.indicator (curvature f)
  have hu := Ω.carrier.isOpen.measurableSet
  have hi : Integrable F volume := (integrable_indicator_iff hu).mpr (int_cont Ω hg)
  have he : (∫ x, curvature f (segmentPoint a x t) ∂Ω.measure) =
      ∫ x in U, F (segmentPoint a x t) := by
    apply setIntegral_congr_fun hu
    intro x hx
    exact (indicator_of_mem (hr x hx) _).symm
  have hi' : Integrable (fun x => F (segmentPoint a x t)) volume :=
    (integrable_comp_smul_iff volume (fun x => F ((1-t) • a + x)) ht.ne').mpr
      (((measurePreserving_add_left volume ((1-t) • a)).integrable_comp hi.aestronglyMeasurable).mpr hi)
  rw [integral_const_mul,he]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi' (Filter.Eventually.of_forall
    fun x => indicator_nonneg (s := U) (f := curvature f) (fun z _ => sq_nonneg _) _))
      (sq_nonneg t)).trans_eq ?_
  rw [show (∫ x, F (segmentPoint a x t)) = _ from Measure.integral_comp_smul_of_nonneg volume
    (fun x => F ((1-t) • a + x)) t (hR := ht.le),integral_add_left_eq_self,smul_eq_mul]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim,show (∫ x, F x) = ∫ x, curvature f x ∂Ω.measure from integral_indicator hu,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_mul]

/-- The square of the radial weight cancels the planar Jacobian.
The vertex itself need not belong to the open cell. -/
theorem vertex_estimate (hf : ContDiff ℝ ∞ f)
    (hr : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ (Ω.carrier : Set Plane),
      segmentPoint a x t ∈ (Ω.carrier : Set Plane))
    {h : ℝ} (hd : ∀ x ∈ (Ω.carrier : Set Plane), ‖x-a‖ ≤ h) :
    (∫ x, remainder f a x ^ 2 ∂Ω.measure) ≤ h^4 * ∫ x, curvature f x ∂Ω.measure := by
  let A := Ioc (0:ℝ) 1
  let G := fun (x : Plane) (t : ℝ) => t^2 * curvature f (segmentPoint a x t)
  have hi : Integrable (Function.uncurry G) (Ω.measure.prod (volume.restrict A)) := by
    rw [EuclideanDomain.measure,Measure.prod_restrict]
    have hc := curvature_continuous hf
    have hG : Continuous (Function.uncurry G) := by
      unfold Function.uncurry G segmentPoint
      fun_prop
    exact (hG.continuousOn.integrableOn_compact
      (Ω.isBounded_carrier.isCompact_closure.prod isCompact_Icc)).mono_set
        (Set.prod_mono subset_closure Ioc_subset_Icc_self)
  trans ∫ x, h^4 * (∫ t in A, G x t) ∂Ω.measure
  · refine integral_mono_ae (int_cont Ω ((remainder_continuous hf a).pow 2))
      (hi.integral_prod_left.const_mul _) ?_
    filter_upwards [ae_inside Ω] with x hx
    simpa only [intervalIntegral.integral_of_le zero_le_one] using remainder_ray hf a x (hd x hx)
  rw [integral_const_mul,integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let E := ∫ x, curvature f x ∂Ω.measure
  trans ∫ _ in A, E
  · refine integral_mono_ae hi.integral_prod_right (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact weighted_ray (curvature_continuous hf) ht.1 (hr t ht)
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const]
  simp [E]

end ShapeAnalysis.FEM.Cell
