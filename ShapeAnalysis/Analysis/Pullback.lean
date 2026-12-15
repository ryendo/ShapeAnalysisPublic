import ShapeAnalysis.Spectrum.SpecGeo
import ShapeAnalysis.Geometry.Triangle
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-! Change of variables on compactly supported tests and their Dirichlet closure. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.SpecGeo

variable {d : ℕ} {Ω D : EuclideanDomain d}

namespace Pullback

def jac (e : Euc d ≃ᴬ[ℝ] Euc d) : ℝ :=
  |(LinearMap.det e.toAffineEquiv.linear.toLinearMap)⁻¹|

theorem det_ne (e : Euc d ≃ᴬ[ℝ] Euc d) :
    LinearMap.det e.toAffineEquiv.linear.toLinearMap ≠ 0 := by
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem jac_pos (e : Euc d ≃ᴬ[ℝ] Euc d) : 0 < jac e :=
  abs_pos.mpr (inv_ne_zero (det_ne e))

theorem change_variables (e : Euc d ≃ᴬ[ℝ] Euc d) (g : Euc d → ℝ) :
    (∫ x, g (e x)) = jac e * ∫ y, g y := by
  let A := e.toAffineEquiv.linear.toContinuousLinearEquiv
  let f := fun y => g (y + e 0)
  have h (x : Euc d) : e x = A x + e 0 :=
    congrFun (AffineMap.decomp e.toAffineEquiv.toAffineMap) x
  conv_lhs => arg 2; ext x; rw [h]
  change (∫ x, f (A.toHomeomorph.toMeasurableEquiv x)) = _
  rw [← integral_map_equiv]
  change (∫ y, f y ∂Measure.map (⇑e.toAffineEquiv.linear.toLinearMap) volume) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_ne e),
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
  exact congrArg (fun s : ℝ => jac e * s) (integral_add_right_eq_self g (e 0))

def test (e : Euc d ≃ᴬ[ℝ] Euc d)
    (hs : e ⁻¹' (Ω.carrier : Set (Euc d)) ⊆ D.carrier) :
    Test Ω →ₗ[ℝ] Test D where
  toFun φ := {
    toFun := φ ∘ e
    contDiff' := φ.contDiff.comp e.toContinuousAffineMap.contDiff
    hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph e.toHomeomorph
    tsupport_subset' := by
      change tsupport (φ ∘ e.toHomeomorph) ⊆ _
      rw [tsupport_comp_eq_preimage φ e.toHomeomorph]
      exact fun _ hx => hs (φ.tsupport_subset hx) }
  map_add' := by intro x y; ext; rfl
  map_smul' := by intro c x; ext; rfl

theorem val_sq (φ : Test Ω) : ‖valTest Ω φ‖ ^ 2 = ∫ x, (φ x)^2 := by
  rw [← real_inner_self_eq_norm_sq, pair Ω (valTest_ae Ω φ)]
  simp only [sq]

theorem grad_sq (φ : Test Ω) : ‖gradTest Ω φ‖ ^ 2 = ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (Ω.carrier : Set (Euc d))) (f := fun x => ‖fderiv ℝ φ x‖^2) ?_)
  · let F : TestFunction Ω.carrier (Euc d) ⊤ := TestFunction.postcompCLM
      (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)
    have hf : (fun x => gradTest Ω φ x) =ᵐ[Ω.measure] F :=
      BoundedContinuousFunction.coeFn_toLp 2 Ω.measure ℝ
        (TestFunction.toBoundedContinuousFunctionCLM ℝ F)
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
    change ‖(InnerProductSpace.toDual ℝ (Euc d)).symm
      ((TestFunction.fderivCLM ℝ ⊤ ⊤ φ) x)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map, TestFunction.fderivCLM_apply_of_le φ (by simp)]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
      (fun ht => hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ ht))), norm_zero, zero_pow (by decide)]

private theorem sq_compact {F : Type*} [NormedAddCommGroup F]
    {f : Euc d → F} (hf : HasCompactSupport f) : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
  hf.comp_left (g := fun z : F => ‖z‖ ^ 2) (by simp)

theorem grad_compact (φ : Test Ω) : HasCompactSupport (fun x => ‖fderiv ℝ φ x‖ ^ 2) :=
  sq_compact (φ.hasCompactSupport.fderiv ℝ)

theorem grad_continuous (φ : Test Ω) : Continuous (fun x => ‖fderiv ℝ φ x‖ ^ 2) :=
  (φ.contDiff.continuous_fderiv (by simp)).norm.pow 2

theorem grad_integrable (φ : Test Ω) : Integrable (fun x => ‖fderiv ℝ φ x‖ ^ 2) volume :=
  (grad_continuous φ).integrable_of_hasCompactSupport (grad_compact φ)

variable (e : Euc d ≃ᴬ[ℝ] Euc d) (hs : e ⁻¹' (Ω.carrier : Set (Euc d)) ⊆ D.carrier)

theorem mass (φ : Test Ω) :
    ‖valTest D (test e hs φ)‖ ^ 2 = jac e * ‖valTest Ω φ‖ ^ 2 := by
  rw [val_sq, val_sq]
  exact change_variables e (fun y => (φ y)^2)

private theorem chain_bound (f : Euc d → ℝ) (hf : Differentiable ℝ f)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, ‖e.toAffineEquiv.linear v‖ ≤ c * ‖v‖)
    (x : Euc d) :
    ‖fderiv ℝ (f ∘ e) x‖ ^ 2 ≤ c ^ 2 * ‖fderiv ℝ f (e x)‖ ^ 2 := by
  have hd := (hf (e x)).hasFDerivAt.comp x (e.toContinuousAffineMap.hasFDerivAt (x := x))
  have hop : ‖e.toContinuousAffineMap.contLinear‖ ≤ c :=
    e.toContinuousAffineMap.contLinear.opNorm_le_bound hc h
  rw [hd.fderiv, ← mul_pow, mul_comm c]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((fderiv ℝ f (e x)).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))) 2

theorem energy {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖e.toAffineEquiv.linear v‖ ≤ c * ‖v‖) (φ : Test Ω) :
    ‖gradTest D (test e hs φ)‖ ^ 2 ≤ c ^ 2 * (jac e * ‖gradTest Ω φ‖ ^ 2) := by
  rw [grad_sq, grad_sq, ← change_variables e (fun y => ‖fderiv ℝ φ y‖ ^ 2), ← integral_const_mul]
  have hint : Integrable (fun x => ‖fderiv ℝ φ (e x)‖ ^ 2) volume :=
    ((grad_continuous φ).comp e.continuous).integrable_of_hasCompactSupport
      ((grad_compact φ).comp_homeomorph e.toHomeomorph)
  refine integral_mono (grad_integrable (test e hs φ)) (hint.const_mul (c^2)) ?_
  exact chain_bound e φ (φ.contDiff.differentiable (by simp)) hc h

def trialMap (Ω : EuclideanDomain d) : Test Ω →ₗ[ℝ] zeroGraph Ω :=
  (smooth Ω).toLinearMap.codRestrict _ (fun f =>
    (smooth Ω).toLinearMap.range.le_topologicalClosure ⟨f, rfl⟩)

theorem dense (Ω : EuclideanDomain d) : DenseRange (trialMap Ω) := by
  intro u
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact u.property

theorem norm_sq {Ω : EuclideanDomain d} (u : zeroGraph Ω) :
    ‖u‖ ^ 2 = ‖valueZero Ω u‖ ^ 2 + ‖gradZero Ω u‖ ^ 2 :=
  @sobolev_norm_sq d Ω (realization Ω) u

/-- Only the linear structure of the parameter space matters.
The estimate controls continuity on the completed image. -/
private theorem extend_linear {A H F : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a : A →ₗ[ℝ] H) (b : A →ₗ[ℝ] F) (ha : DenseRange a)
    (C : ℝ) (h : ∀ x, ‖b x‖ ≤ C * ‖a x‖) :
    ∃ T : H →L[ℝ] F, ∀ x, T (a x) = b x := by
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  exact factor_dense ⟨a, continuous_of_discreteTopology⟩
    ⟨b, continuous_of_discreteTopology⟩ ha C h

private theorem scale_bound {a b j c u v : ℝ} (hj : 0 < j)
    (hx : a^2 = j * u^2) (hy : b^2 ≤ c^2 * (j * v^2)) :
    a^2 + b^2 ≤ (1 + c^2) * j * (u^2 + v^2) := by
  nlinarith only [hx, hy, show 0 ≤ c^2 * j * u^2 by positivity,
    show 0 ≤ j * v^2 by positivity]

theorem trial_bound {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, ‖e.toAffineEquiv.linear v‖ ≤ c * ‖v‖)
    (φ : Test Ω) : ‖trialMap D (test e hs φ)‖ ≤
      Real.sqrt ((1 + c^2) * jac e) * ‖trialMap Ω φ‖ := by
  have hj := jac_pos e
  refine (sq_le_sq₀ (norm_nonneg (trialMap D (test e hs φ))) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity),
    norm_sq, norm_sq]
  exact scale_bound hj (mass e hs φ) (energy e hs hc h φ)

theorem extend {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, ‖e.toAffineEquiv.linear v‖ ≤ c * ‖v‖) :
    ∃ T : zeroGraph Ω →L[ℝ] zeroGraph D, ∀ φ, T (trialMap Ω φ) = trialMap D (test e hs φ) := by
  exact @extend_linear (Test Ω) ↥(zeroGraph Ω) ↥(zeroGraph D) _ _
    (inferInstanceAs (NormedAddCommGroup ↥(zeroGraph Ω)))
    (inferInstanceAs (NormedSpace ℝ ↥(zeroGraph Ω)))
    (inferInstanceAs (NormedAddCommGroup ↥(zeroGraph D)))
    (inferInstanceAs (NormedSpace ℝ ↥(zeroGraph D))) (zeroGraph_complete D)
    (trialMap Ω) ((trialMap D).comp (test e hs)) (dense Ω)
    (Real.sqrt ((1 + c^2) * jac e)) (trial_bound e hs hc h)

theorem value_injective (Ω : EuclideanDomain d) : Function.Injective (valueZero Ω) :=
  (realization Ω).toL2H10_injective

theorem quotient (Ω : EuclideanDomain d) (u : zeroGraph Ω) :
    variationalRayleighQuotient (problem Ω) u = ‖gradZero Ω u‖ ^ 2 / ‖valueZero Ω u‖ ^ 2 := by
  change inner ℝ (gradZero Ω u) (gradZero Ω u) / ‖valueZero Ω u‖ ^ 2 = _
  rw [real_inner_self_eq_norm_sq]

include hs in
theorem exists_transfer {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖e.toAffineEquiv.linear v‖ ≤ c * ‖v‖) :
    ∃ T : zeroGraph Ω →L[ℝ] zeroGraph D, Function.Injective T ∧
      ∀ u, variationalRayleighQuotient (problem D) (T u) ≤
        c ^ 2 * variationalRayleighQuotient (problem Ω) u := by
  obtain ⟨T, hT⟩ := extend e hs hc h
  have hm (u) : ‖valueZero D (T u)‖ ^ 2 = jac e * ‖valueZero Ω u‖ ^ 2 := by
    refine (dense Ω).induction_on
      (p := fun x => ‖valueZero D (T x)‖ ^ 2 = jac e * ‖valueZero Ω x‖ ^ 2) u ?_ ?_
    · exact isClosed_eq (((valueZero D).continuous.comp T.continuous).norm.pow 2)
        (continuous_const.mul ((valueZero Ω).continuous.norm.pow 2))
    · intro φ
      rw [hT]
      exact mass e hs φ
  have hg (u) : ‖gradZero D (T u)‖ ^ 2 ≤ c ^ 2 * (jac e * ‖gradZero Ω u‖ ^ 2) := by
    refine (dense Ω).induction_on
      (p := fun x => ‖gradZero D (T x)‖ ^ 2 ≤ c ^ 2 * (jac e * ‖gradZero Ω x‖ ^ 2)) u ?_ ?_
    · exact isClosed_le (((gradZero D).continuous.comp T.continuous).norm.pow 2)
        (continuous_const.mul (continuous_const.mul ((gradZero Ω).continuous.norm.pow 2)))
    · intro φ
      rw [hT]
      exact energy e hs hc h φ
  refine ⟨T, (injective_iff_map_eq_zero T).mpr ?_, ?_⟩
  · intro u hu
    have h0 := hm u
    rw [hu, map_zero, norm_zero, zero_pow (by decide)] at h0
    by_contra hn
    have hv := (map_ne_zero_iff _ (value_injective Ω)).mpr hn
    exact (mul_pos (jac_pos e) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).ne h0
  · intro u
    rw [quotient, quotient, hm]
    refine (div_le_div_of_nonneg_right (hg u)
      (mul_nonneg (jac_pos e).le (sq_nonneg _))).trans ?_
    rw [mul_div_assoc, mul_div_mul_left _ _ (jac_pos e).ne']

end Pullback
end ShapeAnalysis.SpecGeo
