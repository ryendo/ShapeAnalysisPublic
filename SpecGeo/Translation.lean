module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! L² compactness by translations and finitely many ball integrals. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ContDiff
namespace SpectralGeometry.Translation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [FiniteDimensional ℝ E] [MeasureSpace E] in
private theorem step {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x z : E) :
    (f (x + z) - f x)^2 ≤ ‖z‖^2 *
      ∫ t in (0:ℝ)..1, ‖fderiv ℝ f (x + t • z)‖^2 := by
  let p (t : ℝ) := x + t • z
  let g (t : ℝ) := fderiv ℝ f (p t) z
  let a := f (x+z) - f x
  have hc := (hf.continuous_fderiv (by simp)).comp (show Continuous p by unfold p; fun_prop)
  have hg : Continuous g := hc.clm_apply continuous_const
  have he : (∫ t in (0:ℝ)..1, g t) = a := by
    have hp (t) : HasDerivAt p z t := by
      simpa only [one_smul] using (((hasDerivAt_id' (t:ℝ)).smul_const z).const_add x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ p)
      (fun t _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hp t))
      (hg.intervalIntegrable _ _)]
    simp [p,a]
  have ha : IntervalIntegrable (fun t => (2*a)*g t) volume 0 1 :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hh : (∫ t in (0:ℝ)..1, 2*a*g t - a^2) ≤
      ∫ t in (0:ℝ)..1, ‖z‖^2 * ‖fderiv ℝ f (p t)‖^2 := by
    apply intervalIntegral.integral_mono_on zero_le_one (ha.sub intervalIntegrable_const)
      ((continuous_const.mul (hc.norm.pow 2)).intervalIntegrable _ _)
    intro t _
    have hb : ‖g t‖ ≤ ‖fderiv ℝ f (p t)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at h
    change 2*a*g t - a^2 ≤ ‖z‖^2 * ‖fderiv ℝ f (p t)‖^2
    nlinarith only [h,sq_nonneg (g t-a)]
  rw [intervalIntegral.integral_sub ha intervalIntegrable_const,intervalIntegral.integral_const_mul,
    he,intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hh
  change a^2 ≤ ‖z‖^2 * ∫ t in (0:ℝ)..1, ‖fderiv ℝ f (p t)‖^2
  linarith

variable {U : Set E} (hu : Bornology.IsBounded U) (hm : MeasurableSet U)

include hu in
private theorem prod_int {F : Type} [NormedAddCommGroup F] [MeasureSpace F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)] [SecondCountableTopology F]
    {V : Set F} (hv : IsCompact (closure V)) {g : E × F → ℝ} (hg : Continuous g) :
    Integrable g ((volume.restrict U).prod (volume.restrict V)) := by
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (hu.isCompact_closure.prod hv)).mono_set
    (Set.prod_mono subset_closure subset_closure)

include hu in
theorem estimate {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (z : E) :
    (∫ x in U, (f (x+z)-f x)^2) ≤ ‖z‖^2 * ∫ x, ‖fderiv ℝ f x‖^2 := by
  let I := Ioc (0:ℝ) 1
  let g (x : E) := ‖fderiv ℝ f x‖^2
  have hc : Continuous g := (hf.continuous_fderiv (by simp)).norm.pow 2
  have hg : Integrable g volume := hc.integrable_of_hasCompactSupport
    ((hs.fderiv ℝ).comp_left (g := fun w => ‖w‖^2) (by simp))
  have hp : Integrable (Function.uncurry (fun x t => g (x + t • z)))
      ((volume.restrict U).prod (volume.restrict I)) :=
    prod_int hu (isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal Ioc_subset_Icc_self isClosed_Icc)) (by unfold Function.uncurry; fun_prop)
  have he (x : E) : (f (x+z)-f x)^2 ≤ ‖z‖^2 * ∫ t in I, g (x + t • z) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using step hf x z
  refine (integral_mono ((show Continuous (fun x => (f (x+z)-f x)^2) by
    have := hf.continuous; fun_prop).continuousOn.integrableOn_compact hu.isCompact_closure
      |>.mono_set subset_closure) (hp.integral_prod_left.const_mul _) he).trans ?_
  rw [integral_const_mul]
  simp only [Function.uncurry_apply_pair]
  rw [integral_integral_swap hp]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h (t : ℝ) : (∫ x in U, g (x+t • z)) ≤ ∫ x, g x := by
    have hi := ((measurePreserving_add_right volume (t • z)).integrable_comp
      hg.aestronglyMeasurable).mpr hg
    exact (setIntegral_le_integral hi (Eventually.of_forall fun x => sq_nonneg _)).trans_eq
      (integral_add_right_eq_self g (t • z))
  have hI : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
  refine (integral_mono hp.integral_prod_right (integrable_const _) h).trans_eq ?_
  simp [I,Real.volume_real_Ioc,g]


variable [Nontrivial E]

def size (r : ℝ) : ℝ := volume.real (ball (0 : E) r)

omit [BorelSpace E] [Nontrivial E] in
theorem size_pos {r : ℝ} (hr : 0 < r) : 0 < size (E := E) r :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne

theorem size_eq (a : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball a r) = size (E := E) r := by
  simp only [size,measureReal_def,Measure.addHaar_ball _ _ hr]

theorem double {r : ℝ} (hr : 0 < r) :
    size (E := E) (2*r) = 2^(Module.finrank ℝ E) * size (E := E) r := by
  rw [size,size,measureReal_def,measureReal_def,Measure.addHaar_ball _ _ hr.le,
    Measure.addHaar_ball _ _ (show 0 ≤ 2*r by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  rw [mul_pow,mul_assoc]

def sample (f : E → ℝ) (r : ℝ) (a : E) := ∫ y in ball a r, f y
def errorAt (f : E → ℝ) (r : ℝ) (x : E) := ∫ z in ball (0:E) (2*r), (f (x+z)-f x)^2

theorem local_bound {f : E → ℝ} (hf : Continuous f) {r δ : ℝ} (hr : 0 < r)
    {x a : E} (ha : x ∈ ball a r) (hs : |sample f r a| ≤ size (E := E) r * δ) :
    size (E := E) r * (f x)^2 ≤ 2 * errorAt f r x + 4 * size (E := E) r * δ^2 := by
  let V := ball a r
  let g (y : E) := (f y - f x)^2
  let c := size (E := E) r
  have hc : 0 < c := size_pos hr
  have hi : IntegrableOn f V := (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have hV : IsFiniteMeasure (volume.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hv : volume.real V = c := size_eq a hr.le
  have h₁ : c * (f x)^2 - 2*f x*sample f r a ≤ ∫ y in V, g y := by
    have h := integral_mono (μ := volume.restrict V)
      ((integrable_const ((f x)^2)).sub (hi.const_mul (2*f x)))
      (show Integrable g (volume.restrict V) from ((show Continuous g by unfold g; fun_prop).continuousOn.integrableOn_compact
        (isCompact_closedBall a r)).mono_set ball_subset_closedBall)
      (fun y => show (f x)^2 - 2*f x*f y ≤ (f y - f x)^2 by nlinarith [sq_nonneg (f y)])
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,smul_eq_mul,measureReal_restrict_apply_univ,hv,
      integral_const_mul] at h
    exact h
  have h₂ : (∫ y in V, g y) ≤ errorAt f r x := by
    have hi' : IntegrableOn g (ball x (2*r)) :=
      ((show Continuous g by unfold g; fun_prop).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hsub : V ⊆ ball x (2*r) := by
      intro y hy
      rw [mem_ball] at ha ⊢
      have := mem_ball.mp hy
      linarith [dist_triangle_right y x a]
    refine (setIntegral_mono_set hi' (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hsub)).trans_eq ?_
    rw [← integral_indicator measurableSet_ball,← integral_add_left_eq_self _ x,
      errorAt,← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [indicator,mem_ball,g]
  have hs' := (mul_le_mul_of_nonneg_left hs (abs_nonneg (f x)))
  have h₃ := (le_abs_self (f x * sample f r a)).trans_eq (abs_mul _ _)
  have h₄ := mul_nonneg hc.le (sq_nonneg (|f x|-2*δ))
  rw [sub_sq,sq_abs] at h₄
  change c * (f x)^2 ≤ 2 * errorAt f r x + 4*c*δ^2
  change |f x| * |sample f r a| ≤ |f x| * (c*δ) at hs'
  linarith only [h₁,h₂,h₃,hs',h₄]


include hu hm in
theorem control {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    {r δ : ℝ} (hr : 0 < r) {A : Set E} (hA : U ⊆ ⋃ y ∈ A, ball y r)
    (ha : ∀ a ∈ A, |sample f r a| ≤ size (E := E) r * δ) :
    (∫ x in U, (f x)^2) ≤
      2*2^(Module.finrank ℝ E)*(2*r)^2*(∫ x, ‖fderiv ℝ f x‖^2) + volume.real U * (4*δ^2) := by
  let c := size (E := E) r
  have hc : 0 < c := size_pos hr
  have hU : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hu.measure_lt_top⟩
  let V := ball (0:E) (2*r)
  have hV : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfc := hf.continuous
  have hp : Integrable (Function.uncurry fun x z => (f (x+z) - f x)^2)
      ((volume.restrict U).prod (volume.restrict V)) :=
    prod_int hu (isBounded_ball.isCompact_closure) (by unfold Function.uncurry; fun_prop)
  have hi : Integrable (errorAt f r) (volume.restrict U) := hp.integral_prod_left
  have hj : Integrable (fun x => (f x)^2) (volume.restrict U) :=
    ((hfc.pow 2).continuousOn.integrableOn_compact hu.isCompact_closure).mono_set subset_closure
  have h (x) (hx : x ∈ U) : c*(f x)^2 ≤ 2*errorAt f r x + 4*c*δ^2 := by
    obtain ⟨a,hx⟩ := mem_iUnion.mp (hA hx)
    obtain ⟨hy,hx⟩ := mem_iUnion.mp hx
    exact local_bound hfc hr hx (ha _ hy)
  have h₁ := integral_mono_ae (hj.const_mul c) ((hi.const_mul 2).add (integrable_const (4*c*δ^2)))
    ((ae_restrict_mem hm).mono h)
  simp only [Pi.add_apply,integral_const_mul,integral_add (hi.const_mul 2) (integrable_const _),
    integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at h₁
  let G := ∫ x, ‖fderiv ℝ f x‖^2
  have h₂ : (∫ x in U, errorAt f r x) ≤ (2:ℝ)^(Module.finrank ℝ E)*c*((2*r)^2*G) := by
    unfold errorAt
    rw [integral_integral_swap hp]
    have hh (z) (hz : z ∈ V) : (∫ x in U, (f (x+z)-f x)^2) ≤ (2*r)^2*G := by
      have hb : ‖z‖ < 2*r := by simpa [V,mem_ball] using hz
      exact (estimate hu hf hs z).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hb.le 2) (integral_nonneg fun _ => sq_nonneg _))
    refine (integral_mono_ae hp.integral_prod_right (integrable_const ((2*r)^2*G))
      ((ae_restrict_mem measurableSet_ball).mono hh)).trans_eq ?_
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    exact congrArg (· * ((2*r)^2*G)) (double (E := E) hr)
  apply le_of_mul_le_mul_left _ hc
  unfold G at h₂
  linarith only [h₁,h₂]


set_option maxHeartbeats 550000 in
theorem sample_bound {f : E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {r : ℝ} (hr : 0 < r) (a : E) :
    |sample f r a| ≤ size (E := E) r + ∫ x, (f x)^2 := by
  have hi : Integrable (fun x => (f x)^2) volume :=
    (hf.pow 2).integrable_of_hasCompactSupport (show HasCompactSupport (fun x => (f x)^2) from hs.comp_left (g := fun x : ℝ => x^2) (by norm_num))
  have hV : IsFiniteMeasure (volume.restrict (ball a r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  rw [sample,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hj : IntegrableOn f (ball a r) := (hf.integrable_of_hasCompactSupport hs).integrableOn
  have h := integral_mono (μ := volume.restrict (ball a r)) hj.norm
    ((integrable_const (1:ℝ)).add hi.integrableOn) (fun x => show ‖f x‖ ≤ 1+(f x)^2 by
      rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [sq_nonneg (f x-1),sq_nonneg (f x+1)])
  simp only [Pi.add_apply,integral_add (integrable_const _) hi.integrableOn,integral_const,
    measureReal_restrict_apply_univ,smul_eq_mul,mul_one,size_eq a hr.le] at h
  exact h.trans (add_le_add_right (setIntegral_le_integral hi
    (Eventually.of_forall fun _ => sq_nonneg _)) _)

end SpectralGeometry.Translation
