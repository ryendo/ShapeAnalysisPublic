module

public import SpecGeo.Dirichlet

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped BigOperators Bundle ContDiff Manifold

noncomputable section
universe u v
namespace SpectralGeometry

section
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

theorem Dirichlet.ofRealization : DirichletSpectralTheorem Ω := by
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  exact Dirichlet.spectralTheorem Ω

omit S in
theorem Dirichlet.canonical : @DirichletSpectralTheorem d Ω (Sobolev.realization Ω) :=
  @Dirichlet.ofRealization d Ω (Sobolev.realization Ω)

theorem HasRellichCompactEmbedding.of_h1 (h : IsCompactOperator S.toL2) :
    HasRellichCompactEmbedding Ω :=
  ⟨h,Sobolev.compact_zero Ω⟩

theorem Steklov.ofRealization [B : BoundaryTraceRealization Ω] [HasCompactTrace Ω]
    [HasRellichCompactEmbedding Ω] : SteklovSpectralTheorem Ω := by
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  exact Steklov.spectralTheorem Ω

end

namespace Review
def zeroProblem : VariationalEigenproblem ℝ ℝ := ⟨0, 0, by intro x y; rfl⟩

theorem excludesCommonKernel (lam u : ℝ) : ¬ zeroProblem.IsEigenpair lam u :=
  fun h => h.1 rfl

theorem noSecondLevel (P : VariationalEigenproblem ℝ ℝ) :
    variationalEigenvalue P 2 = none := by
  apply variationalEigenvalue_eq_none_of_finrank_lt
  rw [Module.finrank_self]
  exact Nat.lt_succ_self 1

theorem noThirdSteklov {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] [B : BoundaryTraceRealization Ω]
    [FiniteDimensional ℝ (EuclideanBoundaryL2 Ω)]
    (hd : Module.finrank ℝ (EuclideanBoundaryL2 Ω) = 2) :
    Steklov.eigenvalue Ω 3 = none := by
  apply variationalEigenvalue_eq_none_of_finrank_lt
  rw [hd]
  exact Nat.lt_succ_self 2

set_option synthInstance.maxHeartbeats 100000 in
theorem robinZero {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] [B : BoundaryTraceRealization Ω]
    (k : ℕ) :
    Robin.eigenvalue Ω 0 (Neumann.positiveIndex k) = Neumann.eigenvalue Ω k := by
  have h : robinVariationalProblem Ω 0 = neumannVariationalProblem Ω := by
    simp [robinVariationalProblem, Robin.physicalForm, neumannVariationalProblem]
    ext x y
    simp
  unfold Robin.eigenvalue Neumann.eigenvalue
  rw [h]

theorem weakIdentity {d : ℕ} (Ω : EuclideanDomain d)
    {u : EuclideanL2 Ω} {G : EuclideanGradL2 Ω}
    (h : IsWeakGradient Ω u G) (v : Euc d) (φ : TestFunction Ω.carrier ℝ ⊤) :
    (∫ x, (φ x) * inner ℝ (G x) v) =
       -(∫ x, (LineDeriv.lineDerivOp v φ) x * u x) := by
  have ht := congrArg (fun D : Distribution Ω.carrier ℝ ⊤ => D φ) (h.2.2 v)
  rw [Distribution.lineDerivOp_apply_apply, map_neg] at ht
  have repr (f : Euc d → ℝ) (hf : LocallyIntegrableOn f Ω.carrier volume)
      (ψ : TestFunction Ω.carrier ℝ ⊤) : domainDistribution Ω f ψ = ∫ x, ψ x * f x :=
    TestFunction.integralAgainstBilinCLM_eq_integral
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := ψ) hf
  rw [repr _ h.1, repr _ (h.2.1 v)] at ht
  exact ht.symm

end Review

/-- Small admissible quotients can yield a finite level with no eigenpair. -/
theorem positiveUnattained
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W) (k : SpectralIndex)
    (positive : ∀ u, P.γ u ≠ 0 → 0 < P.a u u)
    (small : ∀ ε : ℝ, 0 < ε → ∃ L : AdmissibleVariationalSubspace P k,
      ∀ u : L.carrier, u ≠ 0 → variationalRayleighQuotient P (u : V) ≤ ε) :
    variationalEigenvalue P k = some 0 ∧ (¬ ∃ u : V, P.IsEigenpair 0 u) := by
  classical
  obtain ⟨A, _⟩ := small 1 one_pos
  have h0 : ∀ u, P.γ u ≠ 0 → 0 ≤ variationalRayleighQuotient P u :=
    fun u hu => div_nonneg (positive u hu).le (sq_nonneg _)
  have valid := IsValidVariationalIndex.of_lowerBound P k ⟨A⟩ 0 h0
  constructor
  · unfold variationalEigenvalue
    rw [dif_pos valid]
    apply congrArg some
    change sInf (variationalMinMaxSet P k) = 0
    apply le_antisymm
    · by_contra! h
      obtain ⟨ε, hε, hlt⟩ := exists_between h
      obtain ⟨L, hL⟩ := small ε hε
      have hsup : variationalSubspaceSup P k L ≤ ε := by
        apply csSup_le L.rayleigh_nonempty
        rintro _ ⟨u, hu, rfl⟩
        exact hL u hu
      exact hlt.not_ge ((csInf_le valid.bddBelow ⟨L, rfl⟩).trans hsup)
    · apply le_csInf valid.nonempty
      rintro _ ⟨L, rfl⟩
      obtain ⟨_, u, hu, rfl⟩ := L.rayleigh_nonempty
      exact (h0 u (L.gamma_ne_zero u hu)).trans (le_csSup L.rayleigh_bddAbove ⟨u, hu, rfl⟩)
  · rintro ⟨u, hu, heq⟩
    exact (positive u hu).ne ((heq u).trans (zero_mul _)).symm

namespace Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d)

theorem test_injective : Function.Injective (valTest Ω) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro φ h
  have hz := (valTest_ae Ω φ).symm
  rw [h] at hz
  have he : ⇑φ =ᵐ[Ω.measure] (fun _ => (0:ℝ)) := hz.trans (Lp.coeFn_zero _ _ _)
  ext x
  by_cases hx : x ∈ (Ω.carrier : Set (Euc d))
  · exact Measure.eqOn_open_of_ae_eq (μ := volume) he Ω.carrier.isOpen
      φ.contDiff.continuous.continuousOn continuousOn_const hx
  exact image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht))

theorem independent_tests (n : ℕ) : ∃ f : Fin n → Test Ω, LinearIndependent ℝ f := by
  let _ : NeZero d := ⟨Ω.positive_dim.ne'⟩
  obtain ⟨z,hz⟩ := Ω.nonempty_carrier
  have hI : Set.Infinite (Ω.carrier : Set (Euc d)) :=
    infinite_of_mem_nhds z (Ω.carrier.isOpen.mem_nhds hz)
  let e := hI.natEmbedding _
  let x : Fin n → Euc d := fun i => (e i.val).val
  have hi : Function.Injective x := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have aux (i : Fin n) : ∃ f : Test Ω, f (x i) = 1 ∧ ∀ j, j ≠ i → f (x j) = 0 := by
    let F := x '' ({i}ᶜ : Set (Fin n))
    have hc : IsClosed F := ((Set.toFinite _).image x).isClosed
    have hex : x i ∈ Fᶜ := by
      rintro ⟨j,hj,he⟩
      exact hj (hi he)
    obtain ⟨f,hfs,hfc,hd,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (inter_mem (Ω.carrier.isOpen.mem_nhds (show x i ∈ Ω.carrier from (e i.val).property))
        (hc.isOpen_compl.mem_nhds hex))
    exact ⟨⟨f,hd,hfc,fun _ h => (hfs h).1⟩,hx,fun j hj =>
      image_eq_zero_of_notMem_tsupport (fun h => (hfs h).2 ⟨j,hj,rfl⟩)⟩
  choose f hf hg using aux
  refine ⟨f,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c h i
  let D : Test Ω →ₗ[ℝ] ℝ :=
    { toFun := fun g => g (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := congrArg D h
  rw [map_sum,Finset.sum_eq_single i,map_smul,map_zero] at he
  · change c i * f i (x i) = 0 at he
    simpa [hf] using he
  · intro j _ hj
    rw [map_smul,show D (f j) = 0 from hg j i (Ne.symm hj),smul_zero]
  · simp

variable [S : InteriorSobolevRealization Ω]

theorem many_trials (n : ℕ) : ∃ f : Fin n → S.H10, LinearIndependent ℝ f := by
  obtain ⟨φ,hφ⟩ := independent_tests Ω n
  have hx (i : Fin n) : ∃ x, S.h10ToH1 x = S.testToH1 (φ i) := by
    change S.testToH1 (φ i) ∈ (S.h10ToH1.toLinearMap.range : Set S.H1)
    rw [S.h10_range_eq_closure_test]
    exact subset_closure ⟨_,rfl⟩
  choose x hx using hx
  refine ⟨x,LinearIndependent.of_comp S.toL2H10.toLinearMap ?_⟩
  have he : S.toL2H10.toLinearMap ∘ x = (valTest Ω).toLinearMap ∘ φ := by
    funext i
    change S.toL2H10 (x i) = valTest Ω (φ i)
    rw [S.toL2H10_spec,hx,eval_test]
  rw [he]
  exact hφ.map' _ (LinearMap.ker_eq_bot.mpr (test_injective Ω))

end Sobolev


section
variable {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem trials_of_injective (P : VariationalEigenproblem V W)
    (h : Function.Injective P.γ) (k : SpectralIndex)
    {f : Fin k.val → V} (hf : LinearIndependent ℝ f) :
    Nonempty (AdmissibleVariationalSubspace P k) := by
  refine ⟨⟨Submodule.span ℝ (Set.range f),Module.Basis.span hf,?_⟩⟩
  exact fun x hx he => hx (Subtype.ext (h (he.trans (map_zero _).symm)))

theorem VariationalSpectralTheorem.some_at {P : VariationalEigenproblem V W}
    (h : VariationalSpectralTheorem P) {k : SpectralIndex} (hk : IsValidVariationalIndex P k) :
    ∃ r, variationalEigenvalue P k = some r ∧ ∃ u, P.IsEigenpair r u :=
  ⟨_,by rw [variationalEigenvalue,dif_pos hk],h.realized ⟨k,hk⟩⟩

theorem CompactVariationalEigenproblem.strict_positive (P : CompactVariationalEigenproblem V W)
    {r : ℝ} {x : V} (h : P.IsEigenpair r x) : 0 < r := by
  have he := P.energy_pos (x := x) (by rintro rfl; exact h.1 (map_zero _))
  rw [h.2,real_inner_self_eq_norm_sq] at he
  exact pos_of_mul_pos_left he (sq_nonneg _)
end

section
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

theorem Dirichlet.valid (k : SpectralIndex) :
    IsValidVariationalIndex (dirichletVariationalProblem Ω) k := by
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  obtain ⟨f,hf⟩ := Sobolev.many_trials Ω k.val
  exact (dirichletProblem Ω).validIndex_of_admissibleSubspace _
    (trials_of_injective (dirichletVariationalProblem Ω) S.toL2H10_injective k hf)

theorem Dirichlet.exists_positive (k : SpectralIndex) :
    ∃ r, Dirichlet.eigenvalue Ω k = some r ∧ 0 < r ∧
      ∃ x, (dirichletVariationalProblem Ω).IsEigenpair r x := by
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  obtain ⟨r,hr,x,hx⟩ := (Dirichlet.ofRealization Ω).some_at (Dirichlet.valid Ω k)
  exact ⟨r,hr,(dirichletProblem Ω).strict_positive (x := x) hx,x,hx⟩

theorem Dirichlet.diverges (b : ℝ) : ∃ N : ℕ, ∀ k : SpectralIndex, N < k.val →
    ∃ r, Dirichlet.eigenvalue Ω k = some r ∧ b < r := by
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  let P := dirichletProblem Ω
  refine ⟨P.countLE b, fun k hk => ?_⟩
  let i : ValidVariationalIndex P.toVariationalEigenproblem := ⟨k,Dirichlet.valid Ω k⟩
  refine ⟨_,?_,lt_of_not_ge (mt (P.level_le_iff i b).mp (not_le.mpr hk))⟩
  rw [Dirichlet.eigenvalue,variationalEigenvalue,dif_pos (Dirichlet.valid Ω k)]
  rfl

theorem Sobolev.h1_trials (n : ℕ) : ∃ f : Fin n → S.H1, LinearIndependent ℝ f := by
  obtain ⟨f,h⟩ := Sobolev.many_trials Ω n
  exact ⟨_,h.map' S.h10ToH1.toLinearMap (LinearMap.ker_eq_bot.mpr S.h10ToH1.injective)⟩

theorem Neumann.valid (k : SpectralIndex) :
    IsValidVariationalIndex (neumannVariationalProblem Ω) k := by
  obtain ⟨f,hf⟩ := Sobolev.h1_trials Ω k.val
  refine IsValidVariationalIndex.of_lowerBound _ k
    (trials_of_injective _ S.toL2_injective _ hf) 0 ?_
  intro u _
  apply div_nonneg _ (sq_nonneg _)
  change 0 ≤ S.gradH1 u u
  rw [S.gradH1_spec,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem Robin.valid [B : BoundaryTraceRealization Ω] (α : ℝ)
    (ht : 0 ≤ α ∨ IsCompactOperator B.trace) (k : SpectralIndex) :
    IsValidVariationalIndex (robinVariationalProblem Ω α) k := by
  obtain ⟨C⟩ := Robin.shift_exists Ω α ht
  obtain ⟨f,hf⟩ := Sobolev.h1_trials Ω k.val
  refine IsValidVariationalIndex.of_lowerBound _ k
    (trials_of_injective _ S.toL2_injective _ hf) (-C.σ) ?_
  intro u hu
  rw [variationalRayleighQuotient,le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))]
  obtain ⟨c,hc,h⟩ := C.coercive
  have hn := (mul_nonneg (mul_nonneg hc.le (norm_nonneg u)) (norm_nonneg u)).trans (h u)
  simp only [shiftedForm,add_apply,smul_apply,smul_eq_mul,S.massH1_spec,
    real_inner_self_eq_norm_sq] at hn
  change -C.σ * ‖S.toL2 u‖ ^ 2 ≤ Robin.physicalForm Ω α u u
  linarith

end


namespace Dirichlet
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

theorem dense :
    (⨆ r : ℝ, variationalEigenspace (dirichletVariationalProblem Ω) r).topologicalClosure = ⊤ := by
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  refine (dirichletProblem Ω).mass_eigenspaces_dense.trans ?_
  rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
  intro u hu
  apply Sobolev.valTest_total Ω
  intro φ
  apply (Submodule.mem_orthogonal' _ _).mp hu
  have hx : S.testToH1 φ ∈ (S.h10ToH1.toLinearMap.range : Set S.H1) := by
    rw [S.h10_range_eq_closure_test]
    exact subset_closure ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := hx
  refine ⟨x,?_⟩
  change S.toL2H10 x = Sobolev.valTest Ω φ
  change S.h10ToH1 x = S.testToH1 φ at hx
  rw [S.toL2H10_spec,hx,Sobolev.eval_test]

omit S in
theorem all_levels (k : SpectralIndex) :
    let _ := Sobolev.realization Ω
    ∃ r, Dirichlet.eigenvalue Ω k = some r ∧ 0 < r ∧
      ∃ x, (dirichletVariationalProblem Ω).IsEigenpair r x :=
  @Dirichlet.exists_positive d Ω (Sobolev.realization Ω) k

end Dirichlet

namespace Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d)

def ambientValue : AmbientTestFunction (d := d) →L[ℝ] EuclideanL2 Ω :=
  (BoundedContinuousFunction.toLp 2 Ω.measure ℝ).comp (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem ambientValue_ae (φ : AmbientTestFunction (d := d)) : (fun x => ambientValue Ω φ x) =ᵐ[Ω.measure] φ :=
  BoundedContinuousFunction.coeFn_toLp 2 Ω.measure ℝ
    (TestFunction.toBoundedContinuousFunctionCLM ℝ φ)

def ambientGradient : AmbientTestFunction (d := d) →L[ℝ] EuclideanGradL2 Ω :=
  (BoundedContinuousFunction.toLp 2 Ω.measure ℝ).comp
    ((TestFunction.toBoundedContinuousFunctionCLM ℝ).comp
      ((TestFunction.postcompCLM
        (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (TestFunction.fderivCLM ℝ ⊤ ⊤)))

theorem ambientGradient_ae (φ : AmbientTestFunction (d := d)) (v : Euc d) :
    (fun x => inner ℝ (ambientGradient Ω φ x) v) =ᵐ[Ω.measure] (fun x => fderiv ℝ φ x v) := by
  let D : TestFunction (⊤ : TopologicalSpace.Opens (Euc d)) (Euc d) ⊤ := TestFunction.postcompCLM
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)
  have h : (fun x => ambientGradient Ω φ x) =ᵐ[Ω.measure] D :=
    BoundedContinuousFunction.coeFn_toLp 2 Ω.measure ℝ (TestFunction.toBoundedContinuousFunctionCLM ℝ D)
  filter_upwards [h] with x hx
  rw [hx]
  change inner ℝ ((InnerProductSpace.toDual ℝ (Euc d)).symm
    ((TestFunction.fderivCLM ℝ ⊤ ⊤ φ) x)) v = _
  rw [InnerProductSpace.toDual_symm_apply, TestFunction.fderivCLM_apply_of_le φ (by simp)]

def ambientDerivative (v : Euc d) :
    AmbientTestFunction (d := d) →L[ℝ] AmbientTestFunction (d := d) := TestFunction.lineDerivCLM ℝ v

theorem ambientDerivative_eq (v : Euc d) (φ : AmbientTestFunction) (x : Euc d) :
    ambientDerivative v φ x = fderiv ℝ φ x v := by
  rw [ambientDerivative,TestFunction.lineDerivCLM_eq_fderivCLM,TestFunction.fderivCLM_apply_of_le φ (by simp)]

theorem ambient_ibp (f : AmbientTestFunction) (φ : Test Ω) (v : Euc d) :
    inner ℝ (component Ω v (ambientGradient Ω f)) (valTest Ω φ) +
      inner ℝ (ambientValue Ω f) (valTest Ω (derivative Ω v φ)) = 0 := by
  have hf := (component_ae Ω v (ambientGradient Ω f)).trans (ambientGradient_ae Ω f v)
  rw [pair Ω hf, pair Ω (ambientValue_ae Ω f)]
  have hi (p : Test Ω) (q : AmbientTestFunction (d := d)) : Integrable (fun x => p x * q x) volume :=
    (p.contDiff.continuous.mul q.contDiff.continuous).integrable_of_hasCompactSupport
      p.hasCompactSupport.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Euc d))) (f := ⇑φ) (g := ⇑f) (v := v)
    (by simpa only [derivative_eq] using hi (derivative Ω v φ) f)
    (by simpa only [ambientDerivative_eq] using hi φ (ambientDerivative v f))
    (hi φ f) (fun x _ => φ.contDiff.differentiable (by simp) x)
    (fun x _ => f.contDiff.differentiable (by simp) x)
  simp_rw [derivative_eq]
  rw [h,neg_add_cancel]

def ambient : AmbientTestFunction (d := d) →L[ℝ] graph Ω :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((ambientValue Ω).prod (ambientGradient Ω))).codRestrict (graph Ω) (fun f v φ => ambient_ibp Ω f φ v)


end Sobolev

section
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

theorem Sobolev.constant_trial : ∃ x : S.H1, S.toL2 x ≠ 0 ∧ S.grad x = 0 := by
  obtain ⟨R,hR,h⟩ := Ω.isBounded_carrier.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Euc d) := ⟨R,R+1,hR,by linarith⟩
  let f : AmbientTestFunction (d := d) :=
    ⟨⇑b,b.contDiff,b.hasCompactSupport,fun _ _ => trivial⟩
  have hf (x : Euc d) (hx : x ∈ Ω.carrier) : f x = 1 :=
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall (h hx))
  have hdf (x : Euc d) (hx : x ∈ Ω.carrier) : fderiv ℝ f x = 0 := by
    have he : ⇑f =ᶠ[𝓝 x] (fun _ => (1:ℝ)) :=
      (Ω.carrier.isOpen.eventually_mem hx).mono hf
    rw [he.fderiv_eq,fderiv_const_apply]
  obtain ⟨u,⟨hu,hg⟩,_⟩ := S.weak_gradient_complete _ _ (actual_weak Ω (ambient Ω f))
  refine ⟨u,?_,?_⟩
  · rw [hu]
    change ambientValue Ω f ≠ 0
    intro hz
    have he := ambientValue_ae Ω f
    rw [hz] at he
    have ha : ∀ᵐ _x ∂Ω.measure, (1:ℝ) = 0 := by
      filter_upwards [he,ae_restrict_mem Ω.carrier.isOpen.measurableSet,
        Lp.coeFn_zero ℝ 2 Ω.measure] with x hh hx hx0
      exact (hf x hx).symm.trans (hh.symm.trans hx0)
    have _ : (ae Ω.measure).NeBot := ae_neBot.mpr
      (mt Measure.restrict_eq_zero.mp (Ω.carrier.isOpen.measure_pos volume Ω.nonempty_carrier).ne')
    exact one_ne_zero ha.exists.choose_spec
  · rw [hg]
    change ambientGradient Ω f = 0
    apply components_total
    intro v
    apply Lp.ext
    filter_upwards [component_ae Ω v (ambientGradient Ω f),ambientGradient_ae Ω f v,
      ae_restrict_mem Ω.carrier.isOpen.measurableSet,Lp.coeFn_zero ℝ 2 Ω.measure] with x h1 h2 hx h3
    rw [h1,h2,hdf x hx,h3]
    rfl

end

theorem gradient_first {V W E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : VariationalEigenproblem V W) (G : V →L[ℝ] E)
    (a : ∀ x y, P.a x y = inner ℝ (G x) (G y))
    {x : V} (h : P.γ x ≠ 0) (hg : G x = 0) :
    variationalEigenvalue P 1 = some 0 ∧ P.IsEigenpair 0 x := by
  have hx : x ≠ 0 := by rintro rfl; exact h (map_zero _)
  let A := Submodule.span ℝ ({x} : Set V)
  have hd : Module.finrank ℝ A = (1 : SpectralIndex).val := finrank_span_singleton hx
  let L : AdmissibleVariationalSubspace P 1 :=
    ⟨A,Module.finBasisOfFinrankEq ℝ A hd,by
      intro u hu
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp u.property
      rw [← hc,map_smul]
      exact smul_ne_zero (by rintro rfl; exact hu (Subtype.ext (hc.symm.trans (zero_smul _ _)))) h⟩
  have hb (u : V) : 0 ≤ variationalRayleighQuotient P u := by
    rw [variationalRayleighQuotient,a,real_inner_self_eq_norm_sq]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv := IsValidVariationalIndex.of_lowerBound P 1 ⟨L⟩ 0 (fun u _ => hb u)
  refine ⟨?_,h,fun v => by rw [a,hg,inner_zero_left,zero_mul]⟩
  rw [variationalEigenvalue,dif_pos hv]
  apply congrArg some
  refine variationalEigenvalueAt_eq_of_bounds _ _ _ ?_ ⟨L,?_⟩
  · intro M
    obtain ⟨_,y,hy,_⟩ := M.rayleigh_nonempty
    exact ⟨y,hy,hb _⟩
  · intro u _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show u.val ∈ A from u.property)
    rw [variationalRayleighQuotient,a,← hc,map_smul,hg,smul_zero,inner_zero_left,zero_div]

section
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

theorem Neumann.first : Neumann.eigenvalue Ω 0 = some 0 ∧ ∃ u, IsNeumannEigenpair Ω 0 u := by
  obtain ⟨x,hx,hg⟩ := Sobolev.constant_trial Ω
  have h := gradient_first (neumannVariationalProblem Ω) S.grad S.gradH1_spec (x := x) hx hg
  exact ⟨h.1,x,h.2⟩

theorem Steklov.first [B : BoundaryTraceRealization Ω] :
    Steklov.eigenvalue Ω 1 = some 0 ∧ ∃ u, IsSteklovEigenpair Ω 0 u := by
  obtain ⟨x,hx,hg⟩ := Sobolev.constant_trial Ω
  have ht : B.trace x ≠ 0 := by
    intro hz
    have hker : x ∈ B.trace.toLinearMap.ker := hz
    rw [B.trace_kernel_eq_h10] at hker
    obtain ⟨y,rfl⟩ := hker
    obtain ⟨c,hc,h⟩ := Sobolev.poincare Ω
    have h0 := h y
    change S.grad (S.h10ToH1 y) = 0 at hg
    rw [S.gradH10_spec,hg,inner_zero_left] at h0
    have hy : y = 0 := by
      by_contra hn
      exact (mul_pos (mul_pos hc (norm_pos_iff.mpr hn)) (norm_pos_iff.mpr hn)).not_ge h0
    rw [hy,map_zero,map_zero] at hx
    exact hx rfl
  have h := gradient_first (steklovVariationalProblem Ω) S.grad S.gradH1_spec (x := x) ht hg
  exact ⟨h.1,x,h.2⟩

end

theorem compact_from_estimates {H E F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : H →L[ℝ] E) (K : H →L[ℝ] F) (hc : IsCompactOperator J)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x, ‖K x‖ ≤ ε * ‖x‖ + C * ‖J x‖) :
    IsCompactOperator K := by
  let U := Metric.closedBall (0:H) 1
  have ht : TotallyBounded (J '' U) := by
    obtain ⟨_,ha,hs⟩ := hc.image_closedBall_subset_compact (f := J.toLinearMap) 1
    exact ha.totallyBounded.subset hs
  apply (isCompactOperator_iff_image_closedBall_subset_compact K.toLinearMap one_pos).mpr
  refine ⟨closure (K '' U),?_,subset_closure⟩
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε he
  obtain ⟨C,hC,h⟩ := hb (ε/4) (by positivity)
  obtain ⟨s,hs,hf,hcov⟩ := Metric.finite_approx_of_totallyBounded ht (ε/2/C) (by positivity)
  obtain ⟨t,ht,hfin,rfl⟩ := hf.exists_subset_finite_image_eq hs
  refine ⟨K '' t,hfin.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,hy⟩ := Set.mem_iUnion.mp (hcov (mem_image_of_mem J hx))
  obtain ⟨⟨y,hyt,rfl⟩,hy⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨K y, Set.mem_iUnion.mpr ⟨mem_image_of_mem _ hyt,?_⟩⟩
  have hy' := ht hyt
  simp only [U,Metric.mem_closedBall,dist_zero_right] at hx hy'
  rw [Metric.mem_ball,dist_eq_norm,← map_sub] at hy ⊢
  have h1 := (lt_div_iff₀ hC).mp hy
  have h2 : ‖x-y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  nlinarith only [h1,h (x-y),mul_le_mul_of_nonneg_left h2 he.le]

theorem factor_dense {D H F : Type*}
    [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : D →L[ℝ] H) (B : D →L[ℝ] F) (hd : DenseRange A)
    (C : ℝ) (hb : ∀ f, ‖B f‖ ≤ C * ‖A f‖) :
    ∃ T : H →L[ℝ] F, ∀ f, T (A f) = B f := by
  let E := A.toLinearMap.range
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_rangeRestrict A.toLinearMap)
  have inv (x : E) : A (g x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hg x)
  let R : E →L[ℝ] F := (B.toLinearMap.comp g).mkContinuous C (fun x => by
    have h := hb (g x); rw [inv] at h; exact h)
  have hd' : DenseRange E.subtypeL := fun y => closure_mono (s := Set.range A) (t := Set.range E.subtypeL)
    (fun _ ⟨x,hx⟩ => ⟨⟨A x,x,rfl⟩,hx⟩) (hd y)
  refine ⟨R.extend E.subtypeL, fun x => ?_⟩
  have hh := R.extend_eq hd' (isometry_subtype_coe.isUniformInducing) (A.rangeRestrict x)
  refine hh.trans ?_
  change B (g (A.rangeRestrict x)) = B x
  have h := hb (g (A.rangeRestrict x) - x)
  rw [map_sub,map_sub,inv,show (A.rangeRestrict x).val = A x from rfl,sub_self,
    norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

namespace Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d)

def restriction {D : EuclideanDomain d} (h : Ω.carrier ≤ D.carrier) (u : EuclideanL2 D) :
    EuclideanL2 Ω :=
  ((Lp.memLp u).mono_measure (show Ω.measure ≤ D.measure from Measure.restrict_mono h le_rfl)).toLp u

theorem restriction_ae {D : EuclideanDomain d} (h : Ω.carrier ≤ D.carrier) (u : EuclideanL2 D) :
    (fun x => restriction Ω h u x) =ᵐ[Ω.measure] (fun x => u x) :=
  ((Lp.memLp u).mono_measure (show Ω.measure ≤ D.measure from Measure.restrict_mono h le_rfl)).coeFn_toLp

theorem extension_compact {D : EuclideanDomain d} (h : Ω.carrier ≤ D.carrier)
    [S : InteriorSobolevRealization Ω] [T : InteriorSobolevRealization D]
    (C : ℝ) (ext : ∀ x : S.H1, ∃ y : T.H10, ‖y‖ ≤ C * ‖x‖ ∧
      (fun z => T.toL2H10 y z) =ᵐ[Ω.measure] (fun z => S.toL2 x z)) :
    HasRellichCompactEmbedding Ω := by
  have hμ : Ω.measure ≤ D.measure := Measure.restrict_mono h le_rfl
  have hr : LipschitzWith 1 (restriction Ω h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Lp.dist_def]
    rw [eLpNorm_congr_ae ((restriction_ae Ω h x).sub (restriction_ae Ω h y))]
    exact ENNReal.toReal_mono ((Lp.memLp x).sub (Lp.memLp y)).2.ne (eLpNorm_mono_measure _ hμ)
  obtain ⟨K,hK,hcov⟩ := (compact_zero D).image_closedBall_subset_compact
    (f := T.toL2H10.toLinearMap) |C|
  apply HasRellichCompactEmbedding.of_h1
  apply (isCompactOperator_iff_image_closedBall_subset_compact S.toL2.toLinearMap one_pos).mpr
  refine ⟨_,hK.image hr.continuous,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hval⟩ := ext x
  refine ⟨T.toL2H10 y,hcov ⟨y,?_,rfl⟩,Lp.ext ((restriction_ae Ω h _).trans hval)⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  exact hy.trans ((mul_le_mul (le_abs_self _) hx (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))
end Sobolev

namespace Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d)

theorem unique_trace [S : InteriorSobolevRealization Ω] (B C : BoundaryTraceRealization Ω) :
    B.trace = C.trace := by
  have hd : DenseRange B.ambientTestToH1 :=
    denseRange_iff_closure_range.mpr B.ambientTest_dense
  apply DFunLike.coe_injective
  apply hd.equalizer B.trace.continuous C.trace.continuous
  funext φ
  have hx : B.ambientTestToH1 φ = C.ambientTestToH1 φ :=
    S.toL2_injective (Lp.ext ((B.ambientTest_toL2_spec φ).trans (C.ambientTest_toL2_spec φ).symm))
  change B.trace (B.ambientTestToH1 φ) = C.trace (B.ambientTestToH1 φ)
  rw [hx]
  have hh := B.trace_ambientTest_spec φ
  rw [hx] at hh
  exact Lp.ext (hh.trans (C.trace_ambientTest_spec φ).symm)

variable [IsFiniteMeasure Ω.boundaryMeasure]

def boundaryValue : AmbientTestFunction (d := d) →L[ℝ] EuclideanBoundaryL2 Ω :=
  (BoundedContinuousFunction.toLp 2 Ω.boundaryMeasure ℝ).comp
    (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem boundaryValue_ae (φ : AmbientTestFunction (d := d)) :
    (fun x => boundaryValue Ω φ x) =ᵐ[Ω.boundaryMeasure] φ :=
  BoundedContinuousFunction.coeFn_toLp 2 Ω.boundaryMeasure ℝ
    (TestFunction.toBoundedContinuousFunctionCLM ℝ φ)

structure SmoothBoundaryData : Prop where
  dense : DenseRange (ambient Ω)
  estimate : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ φ,
    ‖boundaryValue Ω φ‖ ≤ ε * ‖ambient Ω φ‖ + C * ‖ambientValue Ω φ‖
  approximate : ∀ u : graph Ω,
    (u,(0 : EuclideanBoundaryL2 Ω)) ∈ closure (Set.range
      (fun φ => (ambient Ω φ,boundaryValue Ω φ))) → u ∈ zeroGraph Ω

theorem extend_boundary (h : SmoothBoundaryData Ω) :
    ∃ T : graph Ω →L[ℝ] EuclideanBoundaryL2 Ω,
      (∀ φ, T (ambient Ω φ) = boundaryValue Ω φ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x,
        ‖T x‖ ≤ ε * ‖x‖ + C * ‖value Ω x‖) := by
  obtain ⟨C,hC,hb⟩ := h.estimate 1 one_pos
  have h0 (φ) : ‖boundaryValue Ω φ‖ ≤ (1 + C * ‖value Ω‖) * ‖ambient Ω φ‖ := by
    rw [add_mul,mul_assoc]
    exact (hb φ).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((value Ω).le_opNorm (ambient Ω φ)) hC.le))
  obtain ⟨T,hT⟩ := factor_dense _ _ h.dense _ h0
  refine ⟨T,hT,fun ε he => ?_⟩
  obtain ⟨K,hK,hb⟩ := h.estimate ε he
  refine ⟨K,hK,fun x => ?_⟩
  apply h.dense.induction_on (p := fun y => ‖T y‖ ≤ ε * ‖y‖ + K * ‖value Ω y‖) x
    (isClosed_le T.continuous.norm ((continuous_const.mul continuous_norm).add
      (continuous_const.mul (value Ω).continuous.norm)))
  intro φ
  rw [hT]
  exact hb φ

theorem kernel (h : SmoothBoundaryData Ω) (T : graph Ω →L[ℝ] EuclideanBoundaryL2 Ω)
    (hT : ∀ φ, T (ambient Ω φ) = boundaryValue Ω φ) : T.toLinearMap.ker = zeroGraph Ω := by
  apply le_antisymm
  · intro u hu
    apply h.approximate
    change T u = 0 at hu
    have hd := mem_closure_image (continuous_id.prodMk T.continuous).continuousAt (h.dense u)
    rw [← Set.range_comp] at hd
    simp only [Function.comp_def,id_eq,hu,hT] at hd
    exact hd
  · unfold zeroGraph
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨φ,rfl⟩
      let ψ : AmbientTestFunction (d := d) :=
        ⟨φ,φ.contDiff,φ.hasCompactSupport,fun _ _ => trivial⟩
      have ha : smooth Ω φ = ambient Ω ψ := by
        apply value_injective Ω
        exact Lp.ext ((valTest_ae Ω φ).trans (ambientValue_ae Ω ψ).symm)
      change T (smooth Ω φ) = 0
      rw [ha,hT]
      apply Lp.ext
      filter_upwards [boundaryValue_ae Ω ψ,Lp.coeFn_zero ℝ 2 Ω.boundaryMeasure,
        ae_restrict_mem (isClosed_frontier (s := (Ω.carrier : Set (Euc d)))).measurableSet]
        with x hx hz hf
      rw [hx,hz]
      change φ x = 0
      exact image_eq_zero_of_notMem_tsupport (fun ht => hf.2
        (Ω.carrier.isOpen.interior_eq.symm ▸ φ.tsupport_subset ht))
    · exact T.isClosed_ker

end Sobolev


namespace Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d) [IsFiniteMeasure Ω.boundaryMeasure]

attribute [local instance] realization

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem trace_exists (h : SmoothBoundaryData Ω) :
    ∃ B : BoundaryTraceRealization Ω, IsCompactOperator (value Ω) → IsCompactOperator B.trace := by
  obtain ⟨T,hT,hb⟩ := extend_boundary Ω h
  have hk : T.toLinearMap.ker = (realization Ω).h10ToH1.toLinearMap.range := by
    rw [kernel Ω h T hT]
    ext x
    change x ∈ zeroGraph Ω ↔ ∃ y : zeroGraph Ω, (y : graph Ω) = x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  let B : BoundaryTraceRealization Ω := {
    ambientTestToH1 := ambient Ω
    ambientTest_toL2_spec := ambientValue_ae Ω
    ambientTest_dense := h.dense.closure_range
    trace := T
    trace_ambientTest_spec := by
      intro φ
      change (fun x => T (ambient Ω φ) x) =ᵐ[Ω.boundaryMeasure] φ
      rw [hT]
      exact boundaryValue_ae Ω φ
    boundaryMassH1 := squareForm T
    boundaryMassH1_spec := fun _ _ => rfl
    trace_kernel_eq_h10 := hk }
  exact ⟨B,fun hc => compact_from_estimates (value Ω) T hc hb⟩

set_option maxHeartbeats 800000 in
theorem spectra_of_extension {D : EuclideanDomain d} (h : Ω.carrier ≤ D.carrier)
    (C : ℝ) (ext : ∀ x : graph Ω, ∃ y : zeroGraph D, ‖y‖ ≤ C * ‖x‖ ∧
      (fun z => valueZero D y z) =ᵐ[Ω.measure] (fun z => value Ω x z))
    (ht : SmoothBoundaryData Ω) :
    NeumannSpectralTheorem Ω ∧ ∃ B : BoundaryTraceRealization Ω,
      IsCompactOperator B.trace ∧ (∀ α : ℝ, RobinSpectralTheorem Ω α) ∧
        SteklovSpectralTheorem Ω := by
  let R : HasRellichCompactEmbedding Ω := extension_compact Ω h C ext
  obtain ⟨B,hB⟩ := trace_exists Ω ht
  have hc := hB R.h1_toL2_compact
  let _ : HasCompactTrace Ω := ⟨hc⟩
  exact ⟨Neumann.spectralTheorem Ω,B,hc,Robin.spectralTheorem Ω,Steklov.ofRealization Ω⟩

end Sobolev

namespace DisjointBalls
open Sobolev

def r (i : ℕ) : ℝ := (1 / 4 : ℝ)^i
def p (i : ℕ) : Euc 1 := PiLp.single 2 0 (r i)
def U (i : ℕ) := Metric.ball (p i) (r i/8)
theorem rp (i : ℕ) : 0 < r i := by unfold r; positivity
theorem pn (i : ℕ) : ‖p i‖ = r i := by
  rw [p,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos (rp _)]
theorem gap {i j : ℕ} (h : i < j) : r j ≤ r i / 4 := by
  unfold r
  have H := pow_le_pow_of_le_one (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    (by norm_num) (show i+1 ≤ j from h)
  rw [pow_succ] at H
  linarith

def domain : EuclideanDomain 1 where
  positive_dim := one_pos
  carrier := ⟨⋃ i : ℕ, U i, isOpen_iUnion (fun _ => Metric.isOpen_ball)⟩
  nonempty_carrier := ⟨p 0,Set.mem_iUnion.mpr ⟨0,Metric.mem_ball_self (div_pos (rp 0) (by norm_num))⟩⟩
  isBounded_carrier := by
    apply (Metric.isBounded_ball (x := (0 : Euc 1)) (r := 2)).subset
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j, U j from hx)
    have h := norm_sub_norm_le x (p i)
    rw [pn] at h
    rw [U,Metric.mem_ball,dist_eq_norm] at hi
    rw [Metric.mem_ball,dist_zero_right]
    have hi' : r i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

def bump (i : ℕ) : ContDiffBump (p i) :=
  ⟨r i/8,r i/4,by linarith [rp i],by linarith [rp i]⟩

def φ (i : ℕ) : AmbientTestFunction (d := 1) :=
  ⟨⇑(bump i),(bump i).contDiff,(bump i).hasCompactSupport,fun _ _ => trivial⟩

theorem at_component (i j : ℕ) (x : Euc 1) (hx : x ∈ U j) :
    φ i x = if j = i then 1 else 0 := by
  split
  · rename_i e
    subst j
    exact (bump i).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · rename_i e
    apply (bump i).zero_of_le_dist
    change r i / 4 ≤ dist x (p i)
    have h := abs_norm_sub_norm_le x (p j)
    have g := abs_norm_sub_norm_le x (p i)
    rw [pn] at h g
    rw [U,Metric.mem_ball,dist_eq_norm] at hx
    rw [dist_eq_norm]
    rcases lt_or_gt_of_ne e with hj|hj
    · linarith [gap hj,(abs_le.mp h).1,(abs_le.mp g).2,rp j]
    · linarith [gap hj,(abs_le.mp h).2,(abs_le.mp g).1,rp i]

def w (i : ℕ) := ambient domain (φ i)

theorem grad_zero (i : ℕ) : gradient domain (w i) = 0 := by
  change ambientGradient domain (φ i) = 0
  apply components_total
  intro v
  apply Lp.ext
  filter_upwards [component_ae domain v (ambientGradient domain (φ i)),
    ambientGradient_ae domain (φ i) v,ae_restrict_mem domain.carrier.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 domain.measure] with x h1 h2 hx h3
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ k, U k from hx)
  have ho : IsOpen (U j) := Metric.isOpen_ball
  have he : ⇑(φ i) =ᶠ[𝓝 x] (fun _ => if j = i then (1:ℝ) else 0) :=
    (ho.eventually_mem hj).mono (at_component i j)
  rw [h1,h2,he.fderiv_eq,fderiv_const_apply,h3]
  rfl

theorem nz (i : ℕ) : value domain (w i) ≠ 0 := by
  intro hz
  have h := ambientValue_ae domain (φ i)
  change ambientValue domain (φ i) = 0 at hz
  rw [hz] at h
  have hne : (U i).Nonempty := ⟨p i,Metric.mem_ball_self (by linarith [rp i])⟩
  have ho : IsOpen (U i) := Metric.isOpen_ball
  have _ : (ae (volume.restrict (U i))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (ho.measure_pos volume hne).ne')
  have hm : volume.restrict (U i) ≤ domain.measure :=
    Measure.restrict_mono (Set.subset_iUnion U i) le_rfl
  have h0 := (h.symm.trans (Lp.coeFn_zero _ _ _)).filter_mono (ae_mono hm)
  obtain ⟨x,hx,hz'⟩ := ((ae_restrict_mem ho.measurableSet).and h0).exists
  exact one_ne_zero ((by simpa using (at_component i i x hx).symm : (1:ℝ) = φ i x).trans hz')

def u (i : ℕ) := ‖value domain (w i)‖⁻¹ • w i
def f (i : ℕ) := value domain (u i)

theorem unit_norm (i : ℕ) : ‖f i‖ = 1 := by
  rw [f,u,map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz i))]

theorem separation {i j : ℕ} (h : i ≠ j) : 1 ≤ dist (f i) (f j) := by
  rw [dist_eq_norm,← unit_norm i]
  apply Lp.norm_le_norm_of_ae_le
  have repr (k : ℕ) : (fun x => f k x) =ᵐ[domain.measure]
      (fun x => ‖value domain (w k)‖⁻¹ • φ k x) := by
    unfold f u
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul ‖value domain (w k)‖⁻¹ (value domain (w k)),
      ambientValue_ae domain (φ k)] with x hx hf
    exact hx.trans (congrArg (fun v : ℝ => ‖value domain (w k)‖⁻¹ • v) hf)
  filter_upwards [repr i,repr j,ae_restrict_mem domain.carrier.isOpen.measurableSet,
    Lp.coeFn_sub (f i) (f j)] with x hi hj hx hs
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ l, U l from hx)
  rw [hs,Pi.sub_apply,hi,hj,at_component i k x hk,at_component j k x hk]
  by_cases e : k = i
  · subst k
    simp [h]
  · simp [e]

theorem not_compact : ¬ IsCompactOperator (value domain) := by
  intro hc
  obtain ⟨K,hK,hcov⟩ := hc.image_closedBall_subset_compact (f := (value domain).toLinearMap) 1
  have h (i : ℕ) : f i ∈ K := by
    refine hcov ⟨u i,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have hn := @sobolev_norm_sq 1 domain (realization domain) (u i)
    change ‖u i‖ ^ 2 = ‖f i‖ ^ 2 + ‖gradient domain (u i)‖ ^ 2 at hn
    have hg : gradient domain (u i) = 0 := by rw [u,map_smul,grad_zero,smul_zero]
    rw [hg,norm_zero,unit_norm] at hn
    nlinarith
  obtain ⟨a,_,s,hs,ht⟩ := hK.tendsto_subseq h
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp ht.cauchySeq 1 one_pos
  exact (separation (hs.injective.ne (Nat.succ_ne_self N))).not_gt
    (hN (N+1) (Nat.le_succ _))

theorem dirichlet_but_not_full :
    IsCompactOperator (valueZero domain) ∧ ¬ IsCompactOperator (value domain) :=
  ⟨@compact_zero 1 domain (realization domain),not_compact⟩

end DisjointBalls
