-- lean-toolchain: leanprover/lean4:v4.33.1
module
public import SpecGeo.Variational
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped BigOperators Bundle ContDiff Manifold

noncomputable section

universe u v

namespace SpectralGeometry

section MassShift

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem isVariationalEigenpair_shift_iff
    (a mass : ContinuousBilinearForm V) (γ : V →L[ℝ] W)
    (hmass : ∀ u v, mass u v = inner ℝ (γ u) (γ v)) (lam σ : ℝ) (u : V) :
    IsVariationalEigenpair a γ lam u ↔
      IsVariationalEigenpair (a + σ • mass) γ (lam + σ) u := by
  unfold IsVariationalEigenpair
  apply and_congr_right
  intro _
  constructor
  · intro h v
    simp [hmass, h v, add_mul]
  · intro h v
    have h' := h v
    simp only [add_apply, smul_apply,
      smul_eq_mul, hmass, add_mul] at h'
    exact add_right_cancel h'

end MassShift

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure EuclideanDomain (d : ℕ) where
  positive_dim : 0 < d
  carrier : TopologicalSpace.Opens (Euc d)
  nonempty_carrier : (carrier : Set (Euc d)).Nonempty
  isBounded_carrier : Bornology.IsBounded (carrier : Set (Euc d))

noncomputable def EuclideanDomain.measure {d : ℕ}
    (Ω : EuclideanDomain d) : MeasureTheory.Measure (Euc d) :=
  MeasureTheory.volume.restrict (Ω.carrier : Set (Euc d))

noncomputable def EuclideanDomain.boundaryMeasure {d : ℕ}
    (Ω : EuclideanDomain d) : MeasureTheory.Measure (Euc d) :=
  (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)).restrict
    (frontier (Ω.carrier : Set (Euc d)))

structure ConvexEuclideanDomain (d : ℕ)
    extends EuclideanDomain d where
  convex_carrier : Convex ℝ (carrier : Set (Euc d))

structure ManifoldDomain
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (H : Type*) [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  carrier : TopologicalSpace.Opens M
  nonempty_carrier : (carrier : Set M).Nonempty

structure CompactRiemannianManifold
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (H : Type*) [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [EMetricSpace M] [T2Space M]
    [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [CompactSpace M] where
  nonempty_carrier : Nonempty M

abbrev EuclideanL2 {d : ℕ} (Ω : EuclideanDomain d) :=
  ↥(MeasureTheory.Lp ℝ 2 Ω.measure)

abbrev EuclideanGradL2 {d : ℕ} (Ω : EuclideanDomain d) :=
  ↥(MeasureTheory.Lp (Euc d) 2 Ω.measure)

abbrev EuclideanBoundaryL2 {d : ℕ} (Ω : EuclideanDomain d) :=
  ↥(MeasureTheory.Lp ℝ 2 Ω.boundaryMeasure)

noncomputable def domainDistribution {d : ℕ} (Ω : EuclideanDomain d)
    (f : Euc d → ℝ) : Distribution Ω.carrier ℝ ⊤ :=
  TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume f

def IsWeakGradient {d : ℕ} (Ω : EuclideanDomain d)
    (u : EuclideanL2 Ω) (G : EuclideanGradL2 Ω) : Prop :=
  MeasureTheory.LocallyIntegrableOn (fun x => u x)
      (Ω.carrier : Set (Euc d)) MeasureTheory.volume
  ∧
  (∀ v : Euc d,
    MeasureTheory.LocallyIntegrableOn
      (fun x => inner ℝ (G x) v)
      (Ω.carrier : Set (Euc d)) MeasureTheory.volume)
  ∧
  ∀ v : Euc d,
    LineDeriv.lineDerivOp v
        (domainDistribution Ω (fun x => u x))
      =
    domainDistribution Ω (fun x => inner ℝ (G x) v)

class InteriorSobolevRealization {d : ℕ} (Ω : EuclideanDomain d) where
  H1 : Type u
  H10 : Type u

  [h1NormedAddCommGroup : NormedAddCommGroup H1]
  [h1InnerProductSpace : InnerProductSpace ℝ H1]
  [h1CompleteSpace : CompleteSpace H1]

  [h10NormedAddCommGroup : NormedAddCommGroup H10]
  [h10InnerProductSpace : InnerProductSpace ℝ H10]
  [h10CompleteSpace : CompleteSpace H10]

  toL2 : H1 →L[ℝ] EuclideanL2 Ω
  toL2_injective : Function.Injective toL2
  grad : H1 →L[ℝ] EuclideanGradL2 Ω

  weak_gradient :
    ∀ u : H1, IsWeakGradient Ω (toL2 u) (grad u)

  weak_gradient_complete :
    ∀ (f : EuclideanL2 Ω) (G : EuclideanGradL2 Ω),
      IsWeakGradient Ω f G →
      ∃! u : H1, toL2 u = f ∧ grad u = G

  h1_inner_spec :
    ∀ u v : H1,
      inner ℝ u v =
        inner ℝ (toL2 u) (toL2 v) +
        inner ℝ (grad u) (grad v)

  testToH1 : TestFunction Ω.carrier ℝ ⊤ →L[ℝ] H1

  test_toL2_spec :
    ∀ φ : TestFunction Ω.carrier ℝ ⊤,
      (fun x => (toL2 (testToH1 φ)) x)
        =ᵐ[Ω.measure] (fun x => φ x)

  test_grad_spec :
    ∀ (φ : TestFunction Ω.carrier ℝ ⊤) (v : Euc d),
      (fun x => inner ℝ ((grad (testToH1 φ)) x) v)
        =ᵐ[Ω.measure]
      (fun x => (fderiv ℝ (fun y : Euc d => φ y) x) v)

  h10ToH1 : H10 →ₗᵢ[ℝ] H1

  h10_range_eq_closure_test :
    (h10ToH1.toLinearMap.range : Set H1) =
      closure (Set.range testToH1)

  toL2H10 : H10 →L[ℝ] EuclideanL2 Ω
  toL2H10_injective : Function.Injective toL2H10
  toL2H10_spec :
    ∀ u, toL2H10 u = toL2 (h10ToH1 u)

  gradH1 : ContinuousBilinearForm H1
  gradH10 : ContinuousBilinearForm H10
  massH1 : ContinuousBilinearForm H1
  massH10 : ContinuousBilinearForm H10

  gradH1_spec :
    ∀ u v, gradH1 u v = inner ℝ (grad u) (grad v)
  massH1_spec :
    ∀ u v, massH1 u v = inner ℝ (toL2 u) (toL2 v)
  gradH10_spec :
    ∀ u v, gradH10 u v =
      inner ℝ (grad (h10ToH1 u)) (grad (h10ToH1 v))
  massH10_spec :
    ∀ u v, massH10 u v =
      inner ℝ (toL2H10 u) (toL2H10 v)

  gradH1_symmetric : IsSymmetricForm gradH1
  gradH10_symmetric : IsSymmetricForm gradH10

attribute [instance_reducible]
  InteriorSobolevRealization.h1NormedAddCommGroup
  InteriorSobolevRealization.h1InnerProductSpace
  InteriorSobolevRealization.h10NormedAddCommGroup
  InteriorSobolevRealization.h10InnerProductSpace

attribute [instance]
  InteriorSobolevRealization.h1NormedAddCommGroup
  InteriorSobolevRealization.h1InnerProductSpace
  InteriorSobolevRealization.h1CompleteSpace
  InteriorSobolevRealization.h10NormedAddCommGroup
  InteriorSobolevRealization.h10InnerProductSpace
  InteriorSobolevRealization.h10CompleteSpace

class HasDirichletCompactEmbedding {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] : Prop where
  h10_toL2_compact : IsCompactOperator S.toL2H10

class HasRellichCompactEmbedding {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] where
  h1_toL2_compact : IsCompactOperator S.toL2
  h10_toL2_compact : IsCompactOperator S.toL2H10

instance {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]
    [R : HasRellichCompactEmbedding Ω] : HasDirichletCompactEmbedding Ω :=
  ⟨R.h10_toL2_compact⟩

class HasDirichletPoincare {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] where
  gradH10_coercive : IsCoercive S.gradH10

abbrev AmbientTestFunction {d : ℕ} :=
  TestFunction (⊤ : TopologicalSpace.Opens (Euc d)) ℝ ⊤

class BoundaryTraceRealization {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] where
  ambientTestToH1 : AmbientTestFunction →L[ℝ] S.H1

  ambientTest_toL2_spec :
    ∀ φ : AmbientTestFunction,
      (fun x => (S.toL2 (ambientTestToH1 φ)) x)
        =ᵐ[Ω.measure] (fun x => φ x)

  ambientTest_dense :
    closure (Set.range ambientTestToH1) = Set.univ

  trace : S.H1 →L[ℝ] EuclideanBoundaryL2 Ω

  trace_ambientTest_spec :
    ∀ φ : AmbientTestFunction,
      (fun x => (trace (ambientTestToH1 φ)) x)
        =ᵐ[Ω.boundaryMeasure] (fun x => φ x)

  boundaryMassH1 : ContinuousBilinearForm S.H1
  boundaryMassH1_spec :
    ∀ u v, boundaryMassH1 u v = inner ℝ (trace u) (trace v)

  trace_kernel_eq_h10 :
    trace.toLinearMap.ker = S.h10ToH1.toLinearMap.range

class HasCompactTrace {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω] where
  trace_compact : IsCompactOperator B.trace

def dirichletVariationalProblem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] :
    VariationalEigenproblem S.H10 (EuclideanL2 Ω) := {
  a := S.gradH10
  γ := S.toL2H10
  a_symmetric := S.gradH10_symmetric
}

def IsDirichletEigenpair {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    (lam : ℝ) (u : S.H10) : Prop :=
  (dirichletVariationalProblem Ω).IsEigenpair lam u

def dirichletProblem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [R : HasDirichletCompactEmbedding Ω]
    [P : HasDirichletPoincare Ω] :
    CompactVariationalEigenproblem S.H10 (EuclideanL2 Ω) := {
  a := S.gradH10
  γ := S.toL2H10
  a_symmetric := S.gradH10_symmetric
  a_coercive := P.gradH10_coercive
  γ_compact := R.h10_toL2_compact
}

def neumannVariationalProblem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] :
    VariationalEigenproblem S.H1 (EuclideanL2 Ω) := {
  a := S.gradH1
  γ := S.toL2
  a_symmetric := S.gradH1_symmetric
}

def IsNeumannEigenpair {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    (lam : ℝ) (u : S.H1) : Prop :=
  (neumannVariationalProblem Ω).IsEigenpair lam u

namespace Neumann

def shiftedForm {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] (σ : ℝ) :
    ContinuousBilinearForm S.H1 :=
  S.gradH1 + σ • S.massH1

structure ShiftCertificate {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] where
  σ : ℝ
  positive : 0 < σ
  coercive : IsCoercive (shiftedForm Ω σ)
  shifted_symmetric : IsSymmetricForm (shiftedForm Ω σ)

theorem ShiftCertificate.eigenpair_iff {d : ℕ} {Ω : EuclideanDomain d}
    [S : InteriorSobolevRealization Ω]
    (C : ShiftCertificate Ω) (lam : ℝ) (u : S.H1) :
    IsNeumannEigenpair Ω lam u ↔
      IsVariationalEigenpair (shiftedForm Ω C.σ) S.toL2 (lam + C.σ) u := by
  exact isVariationalEigenpair_shift_iff (neumannVariationalProblem Ω).a S.massH1 S.toL2
    S.massH1_spec lam C.σ u

def ShiftCertificate.problem {d : ℕ} {Ω : EuclideanDomain d}
    [S : InteriorSobolevRealization Ω]
    [R : HasRellichCompactEmbedding Ω]
    (C : ShiftCertificate Ω) :
    CompactVariationalEigenproblem S.H1 (EuclideanL2 Ω) := {
  a := shiftedForm Ω C.σ
  γ := S.toL2
  a_symmetric := C.shifted_symmetric
  a_coercive := C.coercive
  γ_compact := R.h1_toL2_compact
}

end Neumann

def Robin.physicalForm {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (α : ℝ) : ContinuousBilinearForm S.H1 :=
  S.gradH1 + α • B.boundaryMassH1

def robinVariationalProblem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (α : ℝ) :
    VariationalEigenproblem S.H1 (EuclideanL2 Ω) := {
  a := Robin.physicalForm Ω α
  γ := S.toL2
  a_symmetric := by
    intro u v
    simp [Robin.physicalForm, S.gradH1_symmetric u v,
      B.boundaryMassH1_spec, real_inner_comm]
}

def IsRobinEigenpair {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (α lam : ℝ) (u : S.H1) : Prop :=
  (robinVariationalProblem Ω α).IsEigenpair lam u

namespace Robin

def shiftedForm {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (α σ : ℝ) : ContinuousBilinearForm S.H1 :=
  physicalForm Ω α + σ • S.massH1

structure ShiftCertificate {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (α : ℝ) where
  σ : ℝ
  coercive : IsCoercive (shiftedForm Ω α σ)
  shifted_symmetric : IsSymmetricForm (shiftedForm Ω α σ)

theorem ShiftCertificate.eigenpair_iff {d : ℕ} {Ω : EuclideanDomain d}
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    {α : ℝ} (C : ShiftCertificate Ω α) (lam : ℝ) (u : S.H1) :
    IsRobinEigenpair Ω α lam u ↔
      IsVariationalEigenpair (shiftedForm Ω α C.σ) S.toL2 (lam + C.σ) u := by
  exact isVariationalEigenpair_shift_iff (robinVariationalProblem Ω α).a S.massH1 S.toL2
    S.massH1_spec lam C.σ u

def ShiftCertificate.problem {d : ℕ} {Ω : EuclideanDomain d}
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    [R : HasRellichCompactEmbedding Ω]
    {α : ℝ} (C : ShiftCertificate Ω α) :
    CompactVariationalEigenproblem S.H1 (EuclideanL2 Ω) := {
  a := shiftedForm Ω α C.σ
  γ := S.toL2
  a_symmetric := C.shifted_symmetric
  a_coercive := C.coercive
  γ_compact := R.h1_toL2_compact
}

end Robin

def steklovVariationalProblem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω] :
    VariationalEigenproblem S.H1 (EuclideanBoundaryL2 Ω) := {
  a := S.gradH1
  γ := B.trace
  a_symmetric := S.gradH1_symmetric
}

def IsSteklovEigenpair {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (lam : ℝ) (u : S.H1) : Prop :=
  (steklovVariationalProblem Ω).IsEigenpair lam u

namespace Steklov

def shiftedForm {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (σ : ℝ) : ContinuousBilinearForm S.H1 :=
  S.gradH1 + σ • B.boundaryMassH1

structure ShiftCertificate {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω] where
  σ : ℝ
  positive : 0 < σ
  coercive : IsCoercive (shiftedForm Ω σ)
  shifted_symmetric : IsSymmetricForm (shiftedForm Ω σ)

theorem ShiftCertificate.eigenpair_iff {d : ℕ} {Ω : EuclideanDomain d}
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (C : ShiftCertificate Ω) (lam : ℝ) (u : S.H1) :
    IsSteklovEigenpair Ω lam u ↔
      IsVariationalEigenpair (shiftedForm Ω C.σ) B.trace (lam + C.σ) u := by
  exact isVariationalEigenpair_shift_iff (steklovVariationalProblem Ω).a B.boundaryMassH1 B.trace
    B.boundaryMassH1_spec lam C.σ u

def ShiftCertificate.problem {d : ℕ} {Ω : EuclideanDomain d}
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    [T : HasCompactTrace Ω]
    (C : ShiftCertificate Ω) :
    CompactVariationalEigenproblem S.H1 (EuclideanBoundaryL2 Ω) := {
  a := shiftedForm Ω C.σ
  γ := B.trace
  a_symmetric := C.shifted_symmetric
  a_coercive := C.coercive
  γ_compact := T.trace_compact
}

end Steklov

section
variable {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W)

theorem finite_mass_criterion [FiniteDimensional ℝ P.γ.toLinearMap.range]
    (c : ℝ) (hc : ∀ u, P.γ u ≠ 0 → c ≤ variationalRayleighQuotient P u)
    (k : SpectralIndex) :
    IsValidVariationalIndex P k ↔ k.val ≤ Module.finrank ℝ P.γ.toLinearMap.range := by
  let F := P.γ.toLinearMap.rangeRestrict
  constructor
  · intro h
    obtain ⟨_,L,rfl⟩ := h.nonempty
    let G := F.comp L.carrier.subtype
    have hi : Function.Injective G := fun _ _ he =>
      L.massMap_injective (congrArg Subtype.val he)
    have hd : Module.finrank ℝ L.carrier = k.val := by
      rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin]
      rfl
    rw [← hd]
    exact LinearMap.finrank_le_finrank_of_injective hi
  · intro hk
    have hd : Module.finrank ℝ (Fin k.val → ℝ) ≤ Module.finrank ℝ P.γ.toLinearMap.range := by
      rwa [Module.finrank_pi,Fintype.card_fin]
    obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hd
    obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective F
      (LinearMap.range_rangeRestrict _)
    let G := g.comp f
    have he (x) : F (G x) = f x := DFunLike.congr_fun hg (f x)
    have hi : Function.Injective G := by
      intro x y h
      exact hf ((he x).symm.trans ((congrArg F h).trans (he y)))
    have hdim : Module.finrank ℝ (LinearMap.range G) = k.val := by
      rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin]
    refine IsValidVariationalIndex.of_lowerBound P k
      ⟨⟨LinearMap.range G,Module.finBasisOfFinrankEq ℝ _ hdim,?_⟩⟩ c hc
    rintro ⟨_,x,rfl⟩ hn hz
    have h0 : F (G x) = 0 := Subtype.ext hz
    rw [he] at h0
    have hx := hf (h0.trans (map_zero _).symm)
    exact hn (Subtype.ext (show G x = 0 by rw [hx,map_zero]))
end

theorem Steklov.valid_iff {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] [B : BoundaryTraceRealization Ω]
    [h : FiniteDimensional ℝ B.trace.toLinearMap.range] (k : SpectralIndex) :
    IsValidVariationalIndex (steklovVariationalProblem Ω) k ↔
      k.val ≤ Module.finrank ℝ B.trace.toLinearMap.range := by
  let _ : FiniteDimensional ℝ (steklovVariationalProblem Ω).γ.toLinearMap.range := h
  refine finite_mass_criterion (steklovVariationalProblem Ω) 0 ?_ k
  intro x _
  apply div_nonneg _ (sq_nonneg _)
  change 0 ≤ S.gradH1 x x
  rw [S.gradH1_spec,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

abbrev DirichletSpectralTheorem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] :=
  VariationalSpectralTheorem (dirichletVariationalProblem Ω)

abbrev NeumannSpectralTheorem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω] :=
  VariationalSpectralTheorem (neumannVariationalProblem Ω)

abbrev RobinSpectralTheorem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (α : ℝ) :=
  VariationalSpectralTheorem (robinVariationalProblem Ω α)

abbrev SteklovSpectralTheorem {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω] :=
  VariationalSpectralTheorem (steklovVariationalProblem Ω)

section SpectrumTransfer

variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {P Q : VariationalEigenproblem V W}

theorem VariationalSpectralTheorem.ofShift
    (hγ : P.γ = Q.γ) (σ : ℝ)
    (henergy : ∀ u, Q.a u u = P.a u u + σ * ‖P.γ u‖ ^ 2)
    (hpairs : ∀ lam u, P.IsEigenpair lam u ↔ Q.IsEigenpair (lam + σ) u)
    (spec : VariationalSpectralTheorem Q) : VariationalSpectralTheorem P := by
  have hreverse : ∀ u, P.a u u = Q.a u u + (-σ) * ‖Q.γ u‖ ^ 2 := by
    intro u
    rw [← hγ, henergy, neg_mul, add_neg_cancel_right]
  let e : ValidVariationalIndex P ≃ ValidVariationalIndex Q := {
    toFun := fun k => ⟨k.val, k.property.translate hγ σ henergy⟩
    invFun := fun k => ⟨k.val, k.property.translate hγ.symm (-σ) hreverse⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hlevel (k : ValidVariationalIndex P) :
      variationalEigenvalueAt Q (e k) = variationalEigenvalueAt P k + σ :=
    variationalEigenvalueAt_translate hγ σ henergy k
  have hspace (lam : ℝ) :
      variationalEigenspace P lam = variationalEigenspace Q (lam + σ) := by
    ext w
    by_cases hw : w = 0
    · simp [hw]
    constructor
    · rintro ⟨u, heq, rfl⟩
      exact ⟨u, ((hpairs lam u).mp ⟨hw, heq⟩).2, by rw [← hγ]⟩
    · rintro ⟨u, heq, rfl⟩
      exact ⟨u, ((hpairs lam u).mpr ⟨hw, heq⟩).2, by rw [hγ]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    obtain ⟨u, hu⟩ := spec.realized (e k)
    rw [hlevel] at hu
    exact ⟨u, (hpairs _ _).mpr hu⟩
  · intro lam u hu
    obtain ⟨j, hj⟩ := spec.complete (lam + σ) u ((hpairs lam u).mp hu)
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [hlevel] at hj
    exact ⟨k, add_right_cancel hj⟩
  · intro lam
    rw [hspace, spec.multiplicity_correct]
    congr 1
    apply Cardinal.mk_congr
    exact (e.subtypeEquiv (fun k => by simp [hlevel])).symm

end SpectrumTransfer

namespace Dirichlet

noncomputable def eigenvalue {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    (k : SpectralIndex) : Option ℝ :=
  variationalEigenvalue (dirichletVariationalProblem Ω) k

end Dirichlet

namespace Neumann

def positiveIndex (k : NeumannSpectralIndex) : SpectralIndex :=
  ⟨k + 1, Nat.succ_pos k⟩

noncomputable def eigenvalue {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    (k : NeumannSpectralIndex) : Option ℝ :=
  variationalEigenvalue
    (neumannVariationalProblem Ω) (positiveIndex k)

end Neumann

namespace Robin

noncomputable def eigenvalue {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (α : ℝ)
    (k : SpectralIndex) : Option ℝ :=
  variationalEigenvalue (robinVariationalProblem Ω α) k

end Robin

namespace Steklov

noncomputable def eigenvalue {d : ℕ} (Ω : EuclideanDomain d)
    [S : InteriorSobolevRealization Ω]
    [B : BoundaryTraceRealization Ω]
    (k : SpectralIndex) : Option ℝ :=
  variationalEigenvalue (steklovVariationalProblem Ω) k

end Steklov

section Physical
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

theorem sobolev_norm_sq (x : S.H1) :
    ‖x‖ ^ 2 = ‖S.toL2 x‖ ^ 2 + ‖S.grad x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using S.h1_inner_spec x x

theorem Dirichlet.spectralTheorem [HasDirichletCompactEmbedding Ω]
    [HasDirichletPoincare Ω] : DirichletSpectralTheorem Ω :=
  (dirichletProblem Ω).spectralTheorem

def Neumann.unitShift : Neumann.ShiftCertificate Ω where
  σ := 1
  positive := one_pos
  coercive := by
    refine ⟨1,one_pos,?_⟩
    intro x
    simp only [Neumann.shiftedForm,add_apply,smul_apply,smul_eq_mul,one_mul,
      S.gradH1_spec,S.massH1_spec,real_inner_self_eq_norm_sq,← sq]
    exact (sobolev_norm_sq Ω x).trans (add_comm _ _) |>.le
  shifted_symmetric := by
    intro x y
    simp [Neumann.shiftedForm,S.gradH1_symmetric x y,S.massH1_spec,real_inner_comm]

theorem Neumann.spectralTheorem [HasRellichCompactEmbedding Ω] :
    NeumannSpectralTheorem Ω := by
  let C := Neumann.unitShift Ω
  refine VariationalSpectralTheorem.ofShift (P := neumannVariationalProblem Ω)
    (Q := C.problem.toVariationalEigenproblem) rfl C.σ ?_ C.eigenpair_iff C.problem.spectralTheorem
  intro x
  change Neumann.shiftedForm Ω C.σ x x = S.gradH1 x x + C.σ * ‖S.toL2 x‖ ^ 2
  simp [Neumann.shiftedForm,S.massH1_spec]

variable [B : BoundaryTraceRealization Ω]

theorem Robin.ofShift [HasRellichCompactEmbedding Ω] {α : ℝ}
    (C : Robin.ShiftCertificate Ω α) : RobinSpectralTheorem Ω α := by
  refine VariationalSpectralTheorem.ofShift (P := robinVariationalProblem Ω α)
    (Q := C.problem.toVariationalEigenproblem) rfl C.σ ?_ C.eigenpair_iff C.problem.spectralTheorem
  intro x
  change Robin.shiftedForm Ω α C.σ x x = Robin.physicalForm Ω α x x + C.σ * ‖S.toL2 x‖ ^ 2
  simp [Robin.shiftedForm,S.massH1_spec]

theorem Robin.shift_exists (α : ℝ)
    (ht : 0 ≤ α ∨ IsCompactOperator B.trace) :
    Nonempty (Robin.ShiftCertificate Ω α) := by
  have bound : ∃ σ : ℝ, ∀ x : S.H1,
      1/2 * ‖x‖ ^ 2 ≤ ‖S.grad x‖ ^ 2 + α * ‖B.trace x‖ ^ 2 + σ * ‖S.toL2 x‖ ^ 2 := by
    rcases ht with hp | hc
    · refine ⟨1,fun x => ?_⟩
      rw [sobolev_norm_sq Ω]
      linarith [sq_nonneg ‖S.grad x‖, sq_nonneg ‖S.toL2 x‖,
        mul_nonneg hp (sq_nonneg ‖B.trace x‖)]
    · obtain ⟨C,_,hC⟩ := compact_estimate B.trace S.toL2 hc S.toL2_injective
        (show 0 < 1 / (2 * (|α| + 1)) by positivity)
      refine ⟨1 + (|α|+1)*C,fun x => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hC x) (show 0 ≤ |α|+1 by positivity)
      have h2 : (|α|+1) * (1/(2*(|α|+1))) = 1/2 := by
        have h : 0 < |α|+1 := by positivity
        field_simp
      rw [mul_add, ← mul_assoc, h2] at h1
      have h3 := mul_le_mul_of_nonneg_right (neg_le_abs α) (sq_nonneg ‖B.trace x‖)
      nlinarith only [h1,h3,sobolev_norm_sq Ω x,sq_nonneg ‖B.trace x‖]
  obtain ⟨σ,hσ⟩ := bound
  refine ⟨⟨σ,⟨1/2,by norm_num,?_⟩,?_⟩⟩
  · intro x
    simpa only [Robin.shiftedForm,Robin.physicalForm,add_apply,smul_apply,smul_eq_mul,
      S.gradH1_spec,B.boundaryMassH1_spec,S.massH1_spec,real_inner_self_eq_norm_sq,
      mul_assoc,pow_two] using hσ x
  · intro x y
    simp [Robin.shiftedForm,Robin.physicalForm,S.gradH1_symmetric x y,
      B.boundaryMassH1_spec,S.massH1_spec,real_inner_comm]

theorem Robin.spectralTheorem [HasRellichCompactEmbedding Ω] [T : HasCompactTrace Ω]
    (α : ℝ) : RobinSpectralTheorem Ω α :=
  Robin.ofShift Ω (Robin.shift_exists Ω α (.inr T.trace_compact)).some

theorem Robin.spectralTheorem_nonneg [HasRellichCompactEmbedding Ω]
    {α : ℝ} (h : 0 ≤ α) : RobinSpectralTheorem Ω α :=
  Robin.ofShift Ω (Robin.shift_exists Ω α (.inl h)).some

theorem Steklov.ofShift [HasCompactTrace Ω]
    (C : Steklov.ShiftCertificate Ω) : SteklovSpectralTheorem Ω := by
  refine VariationalSpectralTheorem.ofShift (P := steklovVariationalProblem Ω)
    (Q := C.problem.toVariationalEigenproblem) rfl C.σ ?_ C.eigenpair_iff C.problem.spectralTheorem
  intro x
  change Steklov.shiftedForm Ω C.σ x x = S.gradH1 x x + C.σ * ‖B.trace x‖ ^ 2
  simp [Steklov.shiftedForm,B.boundaryMassH1_spec]

theorem Steklov.shift_exists [R : HasRellichCompactEmbedding Ω] [D : HasDirichletPoincare Ω] :
    Nonempty (Steklov.ShiftCertificate Ω) := by
  let J := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanGradL2 Ω)
    (EuclideanBoundaryL2 Ω)).symm.toContinuousLinearMap.comp (S.grad.prod B.trace)
  have hj : Function.Injective J := by
    apply (LinearMap.ker_eq_bot (f := J.toLinearMap)).mp
    apply le_antisymm _ bot_le
    intro x hx
    change J x = 0 at hx
    have ht : B.trace x = 0 := congrArg (fun z => z.snd) hx
    have hg : S.grad x = 0 := congrArg (fun z => z.fst) hx
    have hk : x ∈ B.trace.toLinearMap.ker := ht
    rw [B.trace_kernel_eq_h10] at hk
    obtain ⟨y,rfl⟩ := hk
    obtain ⟨c,hc,h⟩ := D.gradH10_coercive
    have hy := h y
    change S.grad (S.h10ToH1 y) = 0 at hg
    rw [S.gradH10_spec,hg,inner_zero_left] at hy
    have hz : y = 0 := by
      by_contra hne
      have hp := norm_pos_iff.mpr hne
      exact (mul_pos (mul_pos hc hp) hp).not_ge hy
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨C,hC,h⟩ := compact_estimate (F := WithLp 2 (EuclideanGradL2 Ω × EuclideanBoundaryL2 Ω)) S.toL2 J R.h1_toL2_compact hj
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨⟨1,one_pos,⟨1/(2*(C+1)),by positivity,?_⟩,?_⟩⟩
  · intro x
    have he := h x
    rw [WithLp.prod_norm_sq_eq_of_L2] at he
    change ‖S.toL2 x‖^2 ≤ 1/2 * ‖x‖^2 + C * (‖S.grad x‖^2 + ‖B.trace x‖^2) at he
    simp only [Steklov.shiftedForm,add_apply,smul_apply,smul_eq_mul,one_mul,
      S.gradH1_spec,B.boundaryMassH1_spec,real_inner_self_eq_norm_sq]
    rw [mul_assoc, ← sq,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [he,sobolev_norm_sq Ω x,sq_nonneg ‖B.trace x‖]
  · intro x y
    simp [Steklov.shiftedForm,S.gradH1_symmetric x y,B.boundaryMassH1_spec,real_inner_comm]

theorem Steklov.spectralTheorem [HasCompactTrace Ω] [HasRellichCompactEmbedding Ω]
    [HasDirichletPoincare Ω] : SteklovSpectralTheorem Ω :=
  Steklov.ofShift Ω (Steklov.shift_exists Ω).some

end Physical

namespace Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d)

instance finiteVolume : IsFiniteMeasure Ω.measure :=
  isFiniteMeasure_restrict.mpr Ω.isBounded_carrier.measure_lt_top.ne

abbrev Test := TestFunction Ω.carrier ℝ ⊤

def valTest : Test Ω →L[ℝ] EuclideanL2 Ω :=
  (BoundedContinuousFunction.toLp 2 Ω.measure ℝ).comp (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem valTest_ae (φ : Test Ω) : (fun x => valTest Ω φ x) =ᵐ[Ω.measure] φ :=
  BoundedContinuousFunction.coeFn_toLp 2 Ω.measure ℝ
    (TestFunction.toBoundedContinuousFunctionCLM ℝ φ)

def gradTest : Test Ω →L[ℝ] EuclideanGradL2 Ω :=
  (BoundedContinuousFunction.toLp 2 Ω.measure ℝ).comp
    ((TestFunction.toBoundedContinuousFunctionCLM ℝ).comp
      ((TestFunction.postcompCLM
        (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (TestFunction.fderivCLM ℝ ⊤ ⊤)))

theorem gradTest_ae (φ : Test Ω) (v : Euc d) :
    (fun x => inner ℝ (gradTest Ω φ x) v) =ᵐ[Ω.measure] (fun x => fderiv ℝ φ x v) := by
  let D : TestFunction Ω.carrier (Euc d) ⊤ := TestFunction.postcompCLM
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)
  have h : (fun x => gradTest Ω φ x) =ᵐ[Ω.measure] D :=
    BoundedContinuousFunction.coeFn_toLp 2 Ω.measure ℝ (TestFunction.toBoundedContinuousFunctionCLM ℝ D)
  filter_upwards [h] with x hx
  rw [hx]
  change inner ℝ ((InnerProductSpace.toDual ℝ (Euc d)).symm
    ((TestFunction.fderivCLM ℝ ⊤ ⊤ φ) x)) v = _
  rw [InnerProductSpace.toDual_symm_apply, TestFunction.fderivCLM_apply_of_le φ (by simp)]

def component (v : Euc d) : EuclideanGradL2 Ω →L[ℝ] EuclideanL2 Ω :=
  (innerSL ℝ v).compLpL 2 Ω.measure

theorem component_ae (v : Euc d) (G : EuclideanGradL2 Ω) :
    (fun x => component Ω v G x) =ᵐ[Ω.measure] (fun x => inner ℝ (G x) v) := by
  filter_upwards [(innerSL ℝ v).coeFn_compLp G] with x hx
  exact hx.trans (real_inner_comm (G x) v)

theorem loc {f : Euc d → ℝ} {g : EuclideanL2 Ω}
    (hf : (fun x => g x) =ᵐ[Ω.measure] f) :
    LocallyIntegrableOn f (Ω.carrier : Set (Euc d)) volume :=
  IntegrableOn.locallyIntegrableOn (((Lp.memLp g).integrable (by norm_num)).congr hf)

theorem pair {f : Euc d → ℝ} {g : EuclideanL2 Ω}
    (hf : (fun x => g x) =ᵐ[Ω.measure] f) (φ : Test Ω) :
    inner ℝ g (valTest Ω φ) = ∫ x, φ x * f x := by
  rw [L2.inner_def]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (Ω.carrier : Set (Euc d))) (f := fun x => φ x * f x) ?_)
  · apply integral_congr_ae
    filter_upwards [hf,valTest_ae Ω φ] with x hx hφ
    change valTest Ω φ x * g x = φ x * f x
    rw [hx,hφ]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht)),zero_mul]

theorem pairing {f : Euc d → ℝ} {g : EuclideanL2 Ω}
    (hf : (fun x => g x) =ᵐ[Ω.measure] f) (φ : Test Ω) :
    domainDistribution Ω f φ = inner ℝ g (valTest Ω φ) := by
  rw [pair Ω hf]
  exact TestFunction.integralAgainstBilinCLM_eq_integral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := φ) (loc Ω hf)

def derivative (v : Euc d) : Test Ω →L[ℝ] Test Ω := TestFunction.lineDerivCLM ℝ v

theorem derivative_eq (v : Euc d) (φ : Test Ω) (x : Euc d) :
    derivative Ω v φ x = fderiv ℝ φ x v := by
  rw [derivative,TestFunction.lineDerivCLM_eq_fderivCLM,TestFunction.fderivCLM_apply_of_le φ (by simp)]

theorem weak_iff (u : EuclideanL2 Ω) (G : EuclideanGradL2 Ω) :
    IsWeakGradient Ω u G ↔ ∀ v : Euc d, ∀ φ : Test Ω,
      inner ℝ (component Ω v G) (valTest Ω φ) +
        inner ℝ u (valTest Ω (derivative Ω v φ)) = 0 := by
  have hu : (fun x => u x) =ᵐ[Ω.measure] fun x => u x := .rfl
  have ht (v : Euc d) (φ : Test Ω) :
      LineDeriv.lineDerivOp v (domainDistribution Ω (fun x => u x)) φ =
      -inner ℝ u (valTest Ω (derivative Ω v φ)) := by
    rw [Distribution.lineDerivOp_apply_apply,map_neg]
    exact congrArg Neg.neg (pairing Ω hu (derivative Ω v φ))
  constructor
  · intro h v φ
    rw [← pairing Ω (component_ae Ω v G),← h.2.2 v,ht,neg_add_cancel]
  · intro h
    refine ⟨loc Ω hu, fun v => loc Ω (component_ae Ω v G),fun v => ?_⟩
    ext φ
    rw [ht, pairing Ω (component_ae Ω v G)]
    exact (eq_neg_of_add_eq_zero_left (h v φ)).symm

theorem valTest_total {u : EuclideanL2 Ω} (h : ∀ φ, inner ℝ u (valTest Ω φ) = 0) : u = 0 := by
  have hu : (fun x => u x) =ᵐ[Ω.measure] fun x => u x := .rfl
  have hz := Ω.carrier.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (loc Ω hu)
  have ha : ∀ᵐ x ∂volume, x ∈ (Ω.carrier : Set (Euc d)) → u x = 0 := by
    apply hz
    intro g hg hc ht
    let φ : Test Ω := ⟨g,hg,hc,ht⟩
    exact (pair Ω hu φ).symm.trans (h φ)
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' Ω.carrier.isOpen.measurableSet).mpr ha,Lp.coeFn_zero ℝ 2 Ω.measure] with x hx hz
  exact hx.trans hz.symm

theorem components_total {G : EuclideanGradL2 Ω} (h : ∀ v, component Ω v G = 0) : G = 0 := by
  have hc (i : Fin d) : ∀ᵐ x ∂Ω.measure, inner ℝ (G x) (EuclideanSpace.basisFun (Fin d) ℝ i) = 0 := by
    have ha := component_ae Ω (EuclideanSpace.basisFun (Fin d) ℝ i) G
    rw [h] at ha
    exact ha.symm.trans (Lp.coeFn_zero _ _ _)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hc,Lp.coeFn_zero (Euc d) 2 Ω.measure] with x hx hz
  rw [hz]
  ext i
  change G x i = 0
  simpa only [EuclideanSpace.inner_basisFun_real] using hx i

end Sobolev

namespace Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d)

abbrev Jet := WithLp 2 (EuclideanL2 Ω × EuclideanGradL2 Ω)

def graph : Submodule ℝ (Jet Ω) where
  carrier := {z | ∀ v : Euc d, ∀ φ : Test Ω, inner ℝ (component Ω v z.snd) (valTest Ω φ) +
      inner ℝ z.fst (valTest Ω (derivative Ω v φ)) = 0}
  zero_mem' := by intro v φ; simp
  add_mem' := by
    intro x y hx hy v φ
    have h := hx v φ
    have g := hy v φ
    simp only [WithLp.add_snd,WithLp.add_fst,map_add,inner_add_left]
    exact (add_add_add_comm _ _ _ _).trans (by rw [h,g,add_zero])
  smul_mem' := by
    intro c x hx v φ
    simp only [WithLp.smul_snd,WithLp.smul_fst,map_smul,real_inner_smul_left,← mul_add,
      hx v φ,mul_zero]

theorem graph_closed : IsClosed (graph Ω : Set (Jet Ω)) := by
  change IsClosed {z : Jet Ω | ∀ v : Euc d, ∀ φ : Test Ω,
    inner ℝ (component Ω v z.snd) (valTest Ω φ) +
      inner ℝ z.fst (valTest Ω (derivative Ω v φ)) = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro v
  apply isClosed_iInter
  intro φ
  exact isClosed_eq (by fun_prop) continuous_const

instance graph_complete : CompleteSpace (graph Ω) :=
  (graph_closed Ω).completeSpace_coe

def value : graph Ω →L[ℝ] EuclideanL2 Ω :=
  (WithLp.fstL 2 ℝ _ _).comp (graph Ω).subtypeL

def gradient : graph Ω →L[ℝ] EuclideanGradL2 Ω :=
  (WithLp.sndL 2 ℝ _ _).comp (graph Ω).subtypeL

theorem actual_weak (x : graph Ω) : IsWeakGradient Ω (value Ω x) (gradient Ω x) :=
  (weak_iff Ω _ _).mpr x.property

theorem value_injective : Function.Injective (value Ω) := by
  intro x y h
  have g : gradient Ω x - gradient Ω y = 0 := by
    apply components_total
    intro v
    apply valTest_total
    intro φ
    rw [map_sub,inner_sub_left]
    have hx := (weak_iff Ω _ _).mp (actual_weak Ω x) v φ
    have hy := (weak_iff Ω _ _).mp (actual_weak Ω y) v φ
    rw [h] at hx
    exact sub_eq_zero.mpr (add_right_cancel (hx.trans hy.symm))
  exact Subtype.ext ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    (Prod.ext h (sub_eq_zero.mp g)))

theorem ibp (f φ : Test Ω) (v : Euc d) :
    inner ℝ (component Ω v (gradTest Ω f)) (valTest Ω φ) +
      inner ℝ (valTest Ω f) (valTest Ω (derivative Ω v φ)) = 0 := by
  have hf := (component_ae Ω v (gradTest Ω f)).trans (gradTest_ae Ω f v)
  rw [pair Ω hf, pair Ω (valTest_ae Ω f)]
  have hi (p q : Test Ω) : Integrable (fun x => p x * q x) volume :=
    (p.contDiff.continuous.mul q.contDiff.continuous).integrable_of_hasCompactSupport
      p.hasCompactSupport.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Euc d))) (f := ⇑φ) (g := ⇑f) (v := v)
    (by simpa only [derivative_eq] using hi (derivative Ω v φ) f)
    (by simpa only [derivative_eq] using hi φ (derivative Ω v f))
    (hi φ f) (fun x _ => φ.contDiff.differentiable (by simp) x)
    (fun x _ => f.contDiff.differentiable (by simp) x)
  simp_rw [derivative_eq]
  rw [h,neg_add_cancel]

def smooth : Test Ω →L[ℝ] graph Ω :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((valTest Ω).prod (gradTest Ω))).codRestrict (graph Ω) (fun f v φ => ibp Ω f φ v)

def zeroGraph : Submodule ℝ (graph Ω) :=
  (smooth Ω).toLinearMap.range.topologicalClosure

instance zeroGraph_complete : CompleteSpace (zeroGraph Ω) := by
  unfold zeroGraph
  infer_instance

def valueZero : zeroGraph Ω →L[ℝ] EuclideanL2 Ω := (value Ω).comp (zeroGraph Ω).subtypeL
def gradZero : zeroGraph Ω →L[ℝ] EuclideanGradL2 Ω := (gradient Ω).comp (zeroGraph Ω).subtypeL

def squareForm {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : H →L[ℝ] E) : ContinuousBilinearForm H :=
  (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp f f

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
@[instance_reducible] def realization : InteriorSobolevRealization.{0} Ω where
  H1 := graph Ω
  H10 := zeroGraph Ω
  toL2 := value Ω
  toL2_injective := value_injective Ω
  grad := gradient Ω
  weak_gradient := actual_weak Ω
  weak_gradient_complete := by
    intro f G h
    refine ⟨⟨WithLp.toLp 2 (f,G),(weak_iff Ω f G).mp h⟩,⟨rfl,rfl⟩,?_⟩
    exact fun x hx => value_injective Ω hx.1
  h1_inner_spec := fun _ _ => rfl
  testToH1 := smooth Ω
  test_toL2_spec := valTest_ae Ω
  test_grad_spec := gradTest_ae Ω
  h10ToH1 := by exact (zeroGraph Ω).subtypeₗᵢ
  h10_range_eq_closure_test := by
    ext x
    change (∃ y : zeroGraph Ω, (y : graph Ω) = x) ↔ x ∈ zeroGraph Ω
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  toL2H10 := valueZero Ω
  toL2H10_injective := (value_injective Ω).comp Subtype.val_injective
  toL2H10_spec := fun _ => rfl
  gradH1 := squareForm (gradient Ω)
  gradH10 := by exact squareForm (gradZero Ω)
  massH1 := squareForm (value Ω)
  massH10 := by exact squareForm (valueZero Ω)
  gradH1_spec := fun _ _ => rfl
  massH1_spec := fun _ _ => rfl
  gradH10_spec := fun _ _ => rfl
  massH10_spec := fun _ _ => rfl
  gradH1_symmetric := fun x y => real_inner_comm (gradient Ω y) (gradient Ω x)
  gradH10_symmetric := fun x y => real_inner_comm (gradZero Ω y) (gradZero Ω x)

end Sobolev

end SpectralGeometry
