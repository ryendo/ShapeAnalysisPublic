import ShapeAnalysis.Analysis.ConformingHat
import ShapeAnalysis.Spectrum.Comparison
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Exact energy transport under an affine change of domain. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo.Pullback
variable {d : ℕ} {Ω D : EuclideanDomain d}

/-- Pointwise transpose of the linear part, acting on weak gradients. -/
def action (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) :
    EuclideanGradL2 Ω →L[ℝ] EuclideanGradL2 Ω :=
  A.adjoint.compLpL 2 Ω.measure

theorem action_bound (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) :
    ‖action Ω A‖ ≤ ‖A‖ := by
  apply le_trans (A.adjoint.norm_compLpL_le (p := 2) (μ := Ω.measure))
  exact (ContinuousLinearMap.adjoint.norm_map A).le

theorem action_ae (A : Euc d →L[ℝ] Euc d) (x : EuclideanGradL2 Ω) :
    ⇑(action Ω A x) =ᵐ[Ω.measure] fun z => A.adjoint (x z) :=
  A.adjoint.coeFn_compLpL x

theorem action_id (Ω : EuclideanDomain d) (x : EuclideanGradL2 Ω) :
    action Ω (ContinuousLinearMap.id ℝ _) x = x := by
  apply Lp.ext
  filter_upwards [action_ae (ContinuousLinearMap.id ℝ _) x] with z hz
  simpa [ContinuousLinearMap.adjoint_id] using hz

theorem action_add (Ω : EuclideanDomain d) (A B : Euc d →L[ℝ] Euc d) :
    action Ω (A+B) = action Ω A + action Ω B := by
  unfold action
  rw [map_add,ContinuousLinearMap.add_compLpL]

theorem action_smul (Ω : EuclideanDomain d) (t : ℝ) (A : Euc d →L[ℝ] Euc d) :
    action Ω (t • A) = t • action Ω A := by
  unfold action
  rw [map_smulₛₗ,ContinuousLinearMap.smul_compLpL]
  rfl

theorem action_comp (Ω : EuclideanDomain d) (A B : Euc d →L[ℝ] Euc d)
    (x : EuclideanGradL2 Ω) :
    action Ω (A.comp B) x = action Ω B (action Ω A x) := by
  apply Lp.ext
  filter_upwards [action_ae (A.comp B) x, action_ae B (action Ω A x), action_ae A x]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContinuousLinearMap.adjoint_comp]
  rfl

private theorem on_test (A : Euc d →L[ℝ] Euc d) (φ : Test Ω) :
    ‖action Ω A (gradTest Ω φ)‖^2 =
      ∫ x, ‖(fderiv ℝ φ x).comp A‖^2 := by
  let R := InnerProductSpace.toDual ℝ (Euc d)
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (Ω.carrier : Set (Euc d))) (f := fun x => ‖(fderiv ℝ φ x).comp A‖^2) ?_)
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [action_ae A (gradTest Ω φ), FEM.Tent.grad_ae φ] with x h₁ h₂
    have he : A.adjoint (R.symm (fderiv ℝ φ x)) = R.symm ((fderiv ℝ φ x).comp A) := by
      apply R.injective
      rw [R.apply_symm_apply]
      ext v
      change inner ℝ (A.adjoint _) v = _
      rw [ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [real_inner_self_eq_norm_sq, h₁, h₂, he, R.symm.norm_map]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
      (fun ht => hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ ht)))]
    simp

variable (e : Euc d ≃ᴬ[ℝ] Euc d)

abbrev linear := e.toContinuousAffineMap.contLinear

/-- Simultaneous transfer of mass and energy, with their common Jacobian. -/
theorem transport_scaled (hs : e ⁻¹' (Ω.carrier : Set (Euc d)) = D.carrier) :
    ∃ T : zeroGraph Ω ≃ₗ[ℝ] zeroGraph D, ∀ x,
      ‖valueZero D (T x)‖^2 = jac e * ‖valueZero Ω x‖^2 ∧
      ‖gradZero D (T x)‖^2 = jac e * ‖action Ω (linear e) (gradZero Ω x)‖^2 := by
  have ht : e.symm ⁻¹' (D.carrier : Set (Euc d)) = Ω.carrier := by
    rw [← hs]
    ext x
    simp
  obtain ⟨T,hT⟩ := extend e hs.subset (norm_nonneg (linear e)) (linear e).le_opNorm
  obtain ⟨S,hS⟩ := extend e.symm ht.subset (norm_nonneg (linear e.symm)) (linear e.symm).le_opNorm
  have hST (x) : S (T x) = x := by
    refine (dense Ω).induction_on (p := fun y => S (T y) = y) x
      (isClosed_eq (S.continuous.comp T.continuous) continuous_id) ?_
    intro φ
    rw [hT,hS]
    congr 1
    ext y
    change φ (e (e.symm y)) = φ y
    rw [e.apply_symm_apply]
  have hTS (x) : T (S x) = x := by
    refine (dense D).induction_on (p := fun y => T (S y) = y) x
      (isClosed_eq (T.continuous.comp S.continuous) continuous_id) ?_
    intro φ
    rw [hS,hT]
    congr 1
    ext y
    change φ (e.symm (e y)) = φ y
    rw [e.symm_apply_apply]
  refine ⟨LinearEquiv.ofBijective T.toLinearMap ⟨Function.LeftInverse.injective hST,
    Function.RightInverse.surjective hTS⟩,?_⟩
  intro x
  have hm : ‖valueZero D (T x)‖^2 = jac e * ‖valueZero Ω x‖^2 := by
    refine (dense Ω).induction_on (p := fun y => ‖valueZero D (T y)‖^2 =
      jac e * ‖valueZero Ω y‖^2) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro φ
    rw [hT]
    exact mass e hs.subset φ
  have hg : ‖gradZero D (T x)‖^2 = jac e * ‖action Ω (linear e) (gradZero Ω x)‖^2 := by
    refine (dense Ω).induction_on (p := fun y => ‖gradZero D (T y)‖^2 =
      jac e * ‖action Ω (linear e) (gradZero Ω y)‖^2) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro φ
    rw [hT]
    change ‖gradTest D (test e hs.subset φ)‖^2 =
      jac e * ‖action Ω (linear e) (gradTest Ω φ)‖^2
    rw [grad_sq, on_test, ← change_variables e (fun y => ‖(fderiv ℝ φ y).comp (linear e)‖^2)]
    apply integral_congr_ae
    filter_upwards with y
    have h := ((φ.contDiff.differentiable (by simp)) (e y)).hasFDerivAt.comp y
      (e.toContinuousAffineMap.hasFDerivAt (x := y))
    change ‖fderiv ℝ (φ ∘ e) y‖^2 = _
    rw [h.fderiv]
  exact ⟨hm,hg⟩

/-- The affine map goes from the moving domain D back to Ω. The
Jacobian cancels, leaving just its transpose acting on gradients. -/
theorem transport (hs : e ⁻¹' (Ω.carrier : Set (Euc d)) = D.carrier) :
    ∃ T : zeroGraph Ω ≃ₗ[ℝ] zeroGraph D, ∀ x,
      variationalRayleighQuotient (problem D) (T x) =
      ‖action Ω (linear e) (gradZero Ω x)‖^2 / ‖valueZero Ω x‖^2 := by
  obtain ⟨T,h⟩ := transport_scaled e hs
  refine ⟨T, fun x => ?_⟩
  obtain ⟨hm,hg⟩ := h x
  rw [quotient,hg,hm,mul_div_mul_left _ _ (jac_pos e).ne']

end ShapeAnalysis.SpecGeo.Pullback
