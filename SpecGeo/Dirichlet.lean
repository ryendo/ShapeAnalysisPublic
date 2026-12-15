module
public import SpecGeo.Forms
public import SpecGeo.Translation

/-! The Dirichlet Poincaré inequality and compact embedding on arbitrary
bounded open sets. Only smooth test functions are translated. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace SpectralGeometry.Sobolev
open Translation
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

theorem eval_test (φ : Test Ω) :
    S.toL2 (S.testToH1 φ) = valTest Ω φ :=
  Lp.ext ((S.test_toL2_spec φ).trans (valTest_ae Ω φ).symm)

theorem extend_to_zero (U : Set S.H1) (hU : IsClosed U)
    (h : ∀ φ, S.testToH1 φ ∈ U) (x : S.H10) : S.h10ToH1 x ∈ U := by
  apply closure_minimal (s := Set.range S.testToH1) (by rintro _ ⟨φ,rfl⟩; exact h φ) hU
  rw [← S.h10_range_eq_closure_test]
  exact ⟨x,rfl⟩

theorem mass_test (φ : Test Ω) :
    ‖S.toL2 (S.testToH1 φ)‖^2 = ∫ x, (φ x)^2 := by
  rw [eval_test, ← real_inner_self_eq_norm_sq, pair Ω (valTest_ae Ω φ)]
  simp only [sq]

theorem mass_local (φ : Test Ω) :
    ‖S.toL2 (S.testToH1 φ)‖^2 = ∫ x in (Ω.carrier : Set (Euc d)), (φ x)^2 := by
  rw [mass_test, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht))]

theorem energy_test (φ : Test Ω) :
    ‖S.grad (S.testToH1 φ)‖^2 = ∫ x, ‖fderiv ℝ φ x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (Ω.carrier : Set (Euc d))) (f := fun x => ‖fderiv ℝ φ x‖^2) ?_)
  · apply integral_congr_ae
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    filter_upwards [ae_all_iff.mpr (fun i => S.test_grad_spec φ (e i))] with x hx
    have he : InnerProductSpace.toDual ℝ (Euc d) (S.grad (S.testToH1 φ) x) =
        fderiv ℝ φ x := by
      apply ContinuousLinearMap.ext_on (s := range e.toBasis) (by rw [e.toBasis.span_eq]; simp)
      rintro _ ⟨i,rfl⟩
      exact hx i
    rw [real_inner_self_eq_norm_sq,← he,LinearIsometryEquiv.norm_map]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
      (fun ht => hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ ht))), norm_zero, zero_pow (by decide)]

theorem poincare : IsCoercive S.gradH10 := by
  let _ : NeZero d := ⟨Ω.positive_dim.ne'⟩
  obtain ⟨R,hR,hr⟩ := Ω.isBounded_carrier.subset_ball_lt 0 0
  obtain ⟨z,hz⟩ := exists_norm_eq (Euc d) (show 0 ≤ 2*R by positivity)
  have h (φ : Test Ω) : ‖S.toL2 (S.testToH1 φ)‖^2 ≤ (2*R)^2 * ‖S.grad (S.testToH1 φ)‖^2 := by
    rw [mass_local, energy_test, ← hz]
    refine le_trans (le_of_eq ?_) (estimate Ω.isBounded_carrier φ.contDiff φ.hasCompactSupport z)
    apply setIntegral_congr_fun Ω.carrier.isOpen.measurableSet
    intro x hx
    have hn : x+z ∉ (Ω.carrier : Set (Euc d)) := by
      intro hy
      have h₁ := hr hx
      have h₂ := hr hy
      rw [mem_ball,dist_zero_right] at h₁ h₂
      have hs := norm_sub_le (x+z) x
      rw [add_sub_cancel_left] at hs
      linarith
    simp [image_eq_zero_of_notMem_tsupport (fun ht => hn (φ.tsupport_subset ht))]
  refine ⟨1/(1+(2*R)^2),by positivity,?_⟩
  intro x
  have he : ‖S.toL2 (S.h10ToH1 x)‖^2 ≤ (2*R)^2 * ‖S.grad (S.h10ToH1 x)‖^2 := by
    refine extend_to_zero Ω {y : S.H1 | ‖S.toL2 y‖^2 ≤ (2*R)^2 * ‖S.grad y‖^2}
      ?_ ?_ x
    · apply isClosed_le <;> fun_prop
    · intro φ
      exact h φ
  rw [S.gradH10_spec,real_inner_self_eq_norm_sq,mul_assoc,← sq,one_div,
    inv_mul_le_iff₀ (by positivity),← S.h10ToH1.norm_map x,sobolev_norm_sq Ω]
  linarith only [he]


set_option maxHeartbeats 650000 in
private theorem compact_tests :
    TotallyBounded ((fun φ : Test Ω => S.toL2 (S.testToH1 φ)) ''
      {φ | ‖S.testToH1 φ‖ < 2}) := by
  classical
  let _ : NeZero d := ⟨Ω.positive_dim.ne'⟩
  let U := (Ω.carrier : Set (Euc d))
  let D := {φ : Test Ω | ‖S.testToH1 φ‖ < 2}
  let L := fun φ : Test Ω => S.toL2 (S.testToH1 φ)
  let C := 128 * (2:ℝ)^(Module.finrank ℝ (Euc d)) + volume.real U * 4
  have hc : 0 < C := by unfold C; positivity
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let r := ε / Real.sqrt (C+1)
  have hr : 0 < r := by unfold r; positivity
  have hsmall : C*r^2 < ε^2 := by
    unfold r
    rw [show (ε / Real.sqrt (C+1))^2 = ε^2/(C+1) by
      rw [div_pow,Real.sq_sqrt (by positivity)],← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hε]
  obtain ⟨A,_,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded
    (Ω.isBounded_carrier.isCompact_closure.totallyBounded.subset subset_closure) r hr
  let _ := hfin.fintype
  let J := fun (φ : Test Ω) (a : A) => sample φ r a.val
  let c := size (E := Euc d) r
  have hp : 0 < c := size_pos hr
  have ht : TotallyBounded (J '' D) := by
    apply (isCompact_closedBall (0 : A → ℝ) (c+4)).totallyBounded.subset
    rintro _ ⟨φ,hφ,rfl⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    change |sample φ r i.val| ≤ c+4
    refine (sample_bound φ.contDiff.continuous φ.hasCompactSupport hr _).trans ?_
    rw [← mass_test Ω]
    change ‖S.testToH1 φ‖ < 2 at hφ
    change c + _ ≤ _
    nlinarith [sobolev_norm_sq Ω (S.testToH1 φ), sq_nonneg ‖S.grad (S.testToH1 φ)‖,
      norm_nonneg (S.testToH1 φ)]
  obtain ⟨B,hB,hf,hnet⟩ := Metric.finite_approx_of_totallyBounded ht (c*r) (by positivity)
  obtain ⟨F,hF,hfinite,rfl⟩ := hf.exists_subset_finite_image_eq hB
  refine ⟨L '' F,hfinite.image _,?_⟩
  rintro _ ⟨φ,hφ,rfl⟩
  obtain ⟨_,hy⟩ := mem_iUnion.mp (hnet (mem_image_of_mem J hφ))
  obtain ⟨⟨ψ,hψ,rfl⟩,hy⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨L ψ,mem_iUnion.mpr ⟨mem_image_of_mem _ hψ,?_⟩⟩
  let f := φ - ψ
  have samples (a : Euc d) (ha : a ∈ A) : |sample f r a| ≤ c*r := by
    have hi : IntegrableOn φ (ball a r) :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
    have hj : IntegrableOn ψ (ball a r) :=
      (ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).integrableOn
    have he : sample f r a = J φ ⟨a,ha⟩ - J ψ ⟨a,ha⟩ :=
      integral_sub hi hj
    rw [he,← Real.norm_eq_abs]
    rw [mem_ball,dist_eq_norm] at hy
    exact (norm_le_pi_norm (J φ - J ψ) ⟨a,ha⟩).trans hy.le
  have h := control Ω.isBounded_carrier Ω.carrier.isOpen.measurableSet f.contDiff
    f.hasCompactSupport hr hcov samples
  rw [← mass_local Ω,← energy_test Ω] at h
  have hg : ‖S.grad (S.testToH1 f)‖^2 ≤ 16 := by
    have hj := hF hψ
    change ‖S.testToH1 ψ‖ < 2 at hj
    change ‖S.testToH1 φ‖ < 2 at hφ
    have hd : ‖S.testToH1 f‖ ≤ 4 := by
      rw [show S.testToH1 f = _ from map_sub S.testToH1 φ ψ]
      exact (norm_sub_le _ _).trans (by linarith)
    nlinarith only [sobolev_norm_sq Ω (S.testToH1 f),sq_nonneg ‖S.toL2 (S.testToH1 f)‖,
      pow_le_pow_left₀ (norm_nonneg _) hd 2]
  change L φ ∈ ball (L ψ) ε
  rw [mem_ball,dist_eq_norm]
  change ‖S.toL2 (S.testToH1 φ) - S.toL2 (S.testToH1 ψ)‖ < ε
  rw [← map_sub,← map_sub]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply lt_of_le_of_lt h
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hg (by positivity)) _) ?_
  unfold C U at hsmall
  linarith only [hsmall]

theorem compact_zero : IsCompactOperator S.toL2H10 := by
  let K := closure ((fun φ : Test Ω => S.toL2 (S.testToH1 φ)) '' {φ | ‖S.testToH1 φ‖ < 2})
  have hc : IsCompact K := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(compact_tests Ω).closure,isClosed_closure.isComplete⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact S.toL2H10.toLinearMap one_pos).mpr
  refine ⟨K,hc,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hx
  have hs := extend_to_zero Ω ({y : S.H1 | 2 ≤ ‖y‖} ∪ S.toL2 ⁻¹' K)
    ((isClosed_le continuous_const continuous_norm).union (hc.isClosed.preimage S.toL2.continuous))
    (fun φ => by
      by_cases hh : 2 ≤ ‖S.testToH1 φ‖
      · exact Or.inl hh
      exact Or.inr (subset_closure ⟨φ,not_le.mp hh,rfl⟩)) x
  change S.toL2H10 x ∈ K
  rw [S.toL2H10_spec]
  exact hs.resolve_left (by
    change ¬ 2 ≤ ‖S.h10ToH1 x‖
    rw [S.h10ToH1.norm_map]
    linarith)

end SpectralGeometry.Sobolev
