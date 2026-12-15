-- lean-toolchain: leanprover/lean4:v4.33.1
module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Dimension.Basic
@[expose] public section


@[expose] public section

open Set Filter Topology MeasureTheory
open scoped BigOperators Bundle ContDiff Manifold

noncomputable section

universe u v

namespace SpectralGeometry

abbrev ContinuousBilinearForm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] (E →L[ℝ] ℝ)

def IsSymmetricForm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ContinuousBilinearForm E) : Prop :=
  ∀ u v, a u v = a v u

def IsVariationalEigenpair
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (a : ContinuousBilinearForm V)
    (γ : V →L[ℝ] W)
    (lam : ℝ) (u : V) : Prop :=
  γ u ≠ 0 ∧
    ∀ v : V, a u v = lam * inner ℝ (γ u) (γ v)

structure VariationalEigenproblem
    (V W : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] where
  a : ContinuousBilinearForm V
  γ : V →L[ℝ] W
  a_symmetric : IsSymmetricForm a

def VariationalEigenproblem.IsEigenpair
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W)
    (lam : ℝ) (u : V) : Prop :=
  IsVariationalEigenpair P.a P.γ lam u

structure CompactVariationalEigenproblem
    (V W : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    extends VariationalEigenproblem V W where
  a_coercive : IsCoercive a
  γ_compact : IsCompactOperator γ

def CompactVariationalEigenproblem.IsEigenpair
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : CompactVariationalEigenproblem V W)
    (lam : ℝ) (u : V) : Prop :=
  P.toVariationalEigenproblem.IsEigenpair lam u

namespace CompactVariationalEigenproblem

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

/-- The Lax--Milgram solution with load determined by the mass image. -/
noncomputable def massSolution : W →L[ℝ] V :=
  P.a_coercive.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp P.γ.adjoint

theorem massSolution_spec (w : W) (v : V) :
    P.a (P.massSolution w) v = inner ℝ w (P.γ v) := by
  rw [← P.a_coercive.continuousLinearEquivOfBilin_apply]
  simpa [massSolution] using P.γ.adjoint_inner_left v w

/-- The compact operator on the mass space whose nonzero eigenvalues are reciprocal. -/
noncomputable def massOperator : W →L[ℝ] W := P.γ.comp P.massSolution

theorem massOperator_compact : IsCompactOperator P.massOperator :=
  P.γ_compact.comp_clm P.massSolution

theorem massOperator_symmetric : P.massOperator.IsSymmetric := by
  intro w z
  change inner ℝ (P.γ (P.massSolution w)) z = inner ℝ w (P.γ (P.massSolution z))
  calc
    _ = inner ℝ z (P.γ (P.massSolution w)) := real_inner_comm _ _
    _ = P.a (P.massSolution z) (P.massSolution w) := (P.massSolution_spec _ _).symm
    _ = P.a (P.massSolution w) (P.massSolution z) := P.a_symmetric _ _
    _ = _ := P.massSolution_spec _ _

theorem massOperator_nonneg (w : W) : 0 ≤ inner ℝ (P.massOperator w) w := by
  change 0 ≤ inner ℝ (P.γ (P.massSolution w)) w
  rw [real_inner_comm, ← P.massSolution_spec w]
  obtain ⟨c, hc, h⟩ := P.a_coercive
  exact (mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).trans (h _)

theorem eigenpair_eq_smul_massSolution {lam : ℝ} {u : V}
    (h : P.IsEigenpair lam u) : u = lam • P.massSolution (P.γ u) := by
  apply P.a_coercive.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  simp only [P.a_coercive.continuousLinearEquivOfBilin_apply,
    map_smul, real_inner_smul_left, P.massSolution_spec]
  exact h.2 v

theorem eigenpair_massOperator {lam : ℝ} {u : V}
    (h : P.IsEigenpair lam u) :
    P.γ u = lam • P.massOperator (P.γ u) := by
  simpa [massOperator] using congrArg P.γ (P.eigenpair_eq_smul_massSolution h)

theorem eigenpair_of_massOperator {lam : ℝ} {w : W} (hw : w ≠ 0)
    (heq : w = lam • P.massOperator w) :
    P.IsEigenpair lam (lam • P.massSolution w) := by
  have hmass : P.γ (lam • P.massSolution w) = w := by simpa [massOperator] using heq.symm
  refine ⟨fun hzero => hw (hmass.symm.trans hzero), ?_⟩
  intro v
  simp [hmass, P.massSolution_spec]

end CompactVariationalEigenproblem

abbrev SpectralIndex := ℕ+
abbrev NeumannSpectralIndex := ℕ

def variationalRayleighQuotient
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W)
    (u : V) : ℝ :=
  P.a u u / ‖P.γ u‖ ^ 2

structure AdmissibleVariationalSubspace
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W)
    (k : SpectralIndex) where
  carrier : Submodule ℝ V
  basis : Module.Basis (Fin k.1) ℝ carrier
  gamma_ne_zero :
    ∀ u : carrier, u ≠ 0 → P.γ (u : V) ≠ 0

def variationalRayleighSet
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W)
    (k : SpectralIndex)
    (L : AdmissibleVariationalSubspace P k) : Set ℝ :=
  {r | ∃ u : L.carrier, u ≠ 0 ∧
      r = variationalRayleighQuotient P (u : V)}

noncomputable def variationalSubspaceSup
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W)
    (k : SpectralIndex)
    (L : AdmissibleVariationalSubspace P k) : ℝ :=
  sSup (variationalRayleighSet P k L)

def variationalMinMaxSet
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : VariationalEigenproblem V W)
    (k : SpectralIndex) : Set ℝ :=
  {c | ∃ L : AdmissibleVariationalSubspace P k,
      c = variationalSubspaceSup P k L}

section ValidIndex

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

structure IsValidVariationalIndex (P : VariationalEigenproblem V W) (k : SpectralIndex) : Prop where
  nonempty : (variationalMinMaxSet P k).Nonempty
  bddBelow : BddBelow (variationalMinMaxSet P k)
  rayleigh_nonempty : ∀ L : AdmissibleVariationalSubspace P k,
    (variationalRayleighSet P k L).Nonempty
  rayleigh_bddAbove : ∀ L : AdmissibleVariationalSubspace P k,
    BddAbove (variationalRayleighSet P k L)

abbrev ValidVariationalIndex (P : VariationalEigenproblem V W) :=
  {k : SpectralIndex // IsValidVariationalIndex P k}

noncomputable def variationalEigenvalueAt
    (P : VariationalEigenproblem V W) (k : ValidVariationalIndex P) : ℝ :=
  sInf (variationalMinMaxSet P k.val)

noncomputable def variationalEigenvalue
    (P : VariationalEigenproblem V W) (k : SpectralIndex) : Option ℝ := by
  classical
  exact if h : IsValidVariationalIndex P k then some (variationalEigenvalueAt P ⟨k, h⟩) else none

theorem variationalEigenvalue_eq_none_of_isEmpty
    (P : VariationalEigenproblem V W) (k : SpectralIndex)
    (h : IsEmpty (AdmissibleVariationalSubspace P k)) :
    variationalEigenvalue P k = none := by
  classical
  have invalid : ¬ IsValidVariationalIndex P k := by
    rintro ⟨⟨_, L, _⟩, _, _, _⟩
    exact h.false L
  simp [variationalEigenvalue, invalid]

theorem variationalEigenvalueAt_eq_of_bounds
    (P : VariationalEigenproblem V W) (k : ValidVariationalIndex P) (r : ℝ)
    (lower : ∀ L : AdmissibleVariationalSubspace P k.val,
      ∃ u : L.carrier, u ≠ 0 ∧ r ≤ variationalRayleighQuotient P (u : V))
    (upper : ∃ L : AdmissibleVariationalSubspace P k.val,
      ∀ u : L.carrier, u ≠ 0 → variationalRayleighQuotient P (u : V) ≤ r) :
    variationalEigenvalueAt P k = r := by
  apply le_antisymm
  · obtain ⟨L, hL⟩ := upper
    have hsup : variationalSubspaceSup P k.val L ≤ r := by
      apply csSup_le (k.property.rayleigh_nonempty L)
      rintro _ ⟨u, hu, rfl⟩
      exact hL u hu
    exact (csInf_le k.property.bddBelow ⟨L, rfl⟩).trans hsup
  · apply le_csInf k.property.nonempty
    rintro _ ⟨L, rfl⟩
    obtain ⟨u, hu, hquot⟩ := lower L
    exact hquot.trans (le_csSup (k.property.rayleigh_bddAbove L) ⟨u, hu, rfl⟩)

def AdmissibleVariationalSubspace.massMap
    {P : VariationalEigenproblem V W} {k : SpectralIndex}
    (L : AdmissibleVariationalSubspace P k) : L.carrier →ₗ[ℝ] W :=
  P.γ.toLinearMap.comp L.carrier.subtype

theorem AdmissibleVariationalSubspace.massMap_injective
    {P : VariationalEigenproblem V W} {k : SpectralIndex}
    (L : AdmissibleVariationalSubspace P k) : Function.Injective L.massMap := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro u hu
  change u = 0
  by_contra hne
  exact L.gamma_ne_zero u hne hu

theorem AdmissibleVariationalSubspace.index_le_finrank
    {P : VariationalEigenproblem V W} {k : SpectralIndex}
    [FiniteDimensional ℝ W] (L : AdmissibleVariationalSubspace P k) :
    k.val ≤ Module.finrank ℝ W := by
  have hdim : Module.finrank ℝ L.carrier = k.val := by
    rw [Module.finrank_eq_card_basis L.basis, Fintype.card_fin]
    rfl
  rw [← hdim]
  exact LinearMap.finrank_le_finrank_of_injective L.massMap_injective

theorem variationalEigenvalue_eq_none_of_finrank_lt
    (P : VariationalEigenproblem V W) (k : SpectralIndex) [FiniteDimensional ℝ W]
    (h : Module.finrank ℝ W < k.val) : variationalEigenvalue P k = none :=
  variationalEigenvalue_eq_none_of_isEmpty P k ⟨fun L => (not_lt_of_ge L.index_le_finrank) h⟩

theorem AdmissibleVariationalSubspace.rayleigh_nonempty
    {P : VariationalEigenproblem V W} {k : SpectralIndex}
    (L : AdmissibleVariationalSubspace P k) :
    (variationalRayleighSet P k L).Nonempty := by
  let i : Fin k.val := ⟨0, k.property⟩
  exact ⟨_, L.basis i, L.basis.ne_zero i, rfl⟩

theorem AdmissibleVariationalSubspace.rayleigh_bddAbove
    {P : VariationalEigenproblem V W} {k : SpectralIndex}
    (L : AdmissibleVariationalSubspace P k) :
    BddAbove (variationalRayleighSet P k L) := by
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  obtain ⟨K, _, hK⟩ := L.massMap.injective_iff_antilipschitz.mp L.massMap_injective
  refine ⟨‖P.a‖ * (K : ℝ) ^ 2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hnorm : ‖(u : V)‖ ≤ (K : ℝ) * ‖P.γ (u : V)‖ := by
    simpa [dist_eq_norm, AdmissibleVariationalSubspace.massMap] using hK.le_mul_dist u 0
  have hden : 0 < ‖P.γ (u : V)‖ ^ 2 :=
    sq_pos_iff.mpr (norm_ne_zero_iff.mpr (L.gamma_ne_zero u hu))
  apply (div_le_iff₀ hden).mpr
  calc
    P.a (u : V) (u : V) ≤ ‖P.a (u : V) (u : V)‖ := le_abs_self _
    _ ≤ ‖P.a (u : V)‖ * ‖(u : V)‖ := (P.a (u : V)).le_opNorm _
    _ ≤ (‖P.a‖ * ‖(u : V)‖) * ‖(u : V)‖ :=
      mul_le_mul_of_nonneg_right (P.a.le_opNorm _) (norm_nonneg _)
    _ = ‖P.a‖ * ‖(u : V)‖ ^ 2 := by rw [pow_two, mul_assoc]
    _ ≤ ‖P.a‖ * ((K : ℝ) * ‖P.γ (u : V)‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (u : V)) hnorm 2) (norm_nonneg P.a)
    _ = _ := by rw [mul_pow, mul_assoc]

theorem IsValidVariationalIndex.of_lowerBound
    (P : VariationalEigenproblem V W) (k : SpectralIndex)
    (hL : Nonempty (AdmissibleVariationalSubspace P k)) (c : ℝ)
    (h : ∀ u, P.γ u ≠ 0 → c ≤ variationalRayleighQuotient P u) :
    IsValidVariationalIndex P k := by
  obtain ⟨L⟩ := hL
  refine ⟨⟨_, L, rfl⟩, ⟨c, ?_⟩, fun M => M.rayleigh_nonempty, fun M => M.rayleigh_bddAbove⟩
  rintro _ ⟨M, rfl⟩
  obtain ⟨_, u, hu, rfl⟩ := M.rayleigh_nonempty
  exact (h u (M.gamma_ne_zero u hu)).trans (le_csSup M.rayleigh_bddAbove ⟨u, hu, rfl⟩)

end ValidIndex

section TranslatingLevels

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {P Q : VariationalEigenproblem V W}

def AdmissibleVariationalSubspace.massCongr
    (hγ : P.γ = Q.γ) (k : SpectralIndex) :
    AdmissibleVariationalSubspace P k ≃ AdmissibleVariationalSubspace Q k where
  toFun L := ⟨L.carrier, L.basis, fun u hu => hγ ▸ L.gamma_ne_zero u hu⟩
  invFun L := ⟨L.carrier, L.basis, fun u hu => hγ.symm ▸ L.gamma_ne_zero u hu⟩
  left_inv L := by cases L; rfl
  right_inv L := by cases L; rfl

theorem variationalRayleighQuotient_translate
    (hγ : P.γ = Q.γ) (σ : ℝ)
    (henergy : ∀ u, Q.a u u = P.a u u + σ * ‖P.γ u‖ ^ 2)
    (u : V) (hu : P.γ u ≠ 0) :
    variationalRayleighQuotient Q u = variationalRayleighQuotient P u + σ := by
  unfold variationalRayleighQuotient
  rw [← hγ, henergy, add_div, mul_div_cancel_right₀ _]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hu)

theorem variationalRayleighSet_translate
    (hγ : P.γ = Q.γ) (σ : ℝ)
    (henergy : ∀ u, Q.a u u = P.a u u + σ * ‖P.γ u‖ ^ 2)
    (k : SpectralIndex) (L : AdmissibleVariationalSubspace P k) :
    variationalRayleighSet Q k (AdmissibleVariationalSubspace.massCongr hγ k L) =
      (OrderIso.addRight σ) '' variationalRayleighSet P k L := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩,
      (variationalRayleighQuotient_translate hγ σ henergy u (L.gamma_ne_zero u hu)).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu,
      (variationalRayleighQuotient_translate hγ σ henergy u (L.gamma_ne_zero u hu)).symm⟩

theorem variationalSubspaceSup_translate
    (hγ : P.γ = Q.γ) (σ : ℝ)
    (henergy : ∀ u, Q.a u u = P.a u u + σ * ‖P.γ u‖ ^ 2)
    (k : SpectralIndex) (L : AdmissibleVariationalSubspace P k) :
    variationalSubspaceSup Q k (AdmissibleVariationalSubspace.massCongr hγ k L) =
      variationalSubspaceSup P k L + σ := by
  unfold variationalSubspaceSup
  rw [variationalRayleighSet_translate hγ σ henergy]
  exact ((OrderIso.addRight σ).map_csSup' L.rayleigh_nonempty L.rayleigh_bddAbove).symm

theorem variationalMinMaxSet_translate
    (hγ : P.γ = Q.γ) (σ : ℝ)
    (henergy : ∀ u, Q.a u u = P.a u u + σ * ‖P.γ u‖ ^ 2) (k : SpectralIndex) :
    variationalMinMaxSet Q k = (OrderIso.addRight σ) '' variationalMinMaxSet P k := by
  let e := AdmissibleVariationalSubspace.massCongr hγ k
  ext r
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨L, rfl⟩ := e.surjective M
    exact ⟨_, ⟨L, rfl⟩, (variationalSubspaceSup_translate hγ σ henergy k L).symm⟩
  · rintro ⟨_, ⟨L, rfl⟩, rfl⟩
    exact ⟨e L, (variationalSubspaceSup_translate hγ σ henergy k L).symm⟩

theorem IsValidVariationalIndex.translate
    (hγ : P.γ = Q.γ) (σ : ℝ)
    (henergy : ∀ u, Q.a u u = P.a u u + σ * ‖P.γ u‖ ^ 2)
    {k : SpectralIndex} (h : IsValidVariationalIndex P k) : IsValidVariationalIndex Q k := by
  refine ⟨?_, ?_, fun L => L.rayleigh_nonempty, fun L => L.rayleigh_bddAbove⟩
  · rw [variationalMinMaxSet_translate hγ σ henergy]
    exact h.nonempty.image _
  · rw [variationalMinMaxSet_translate hγ σ henergy]
    exact (OrderIso.addRight σ).monotone.map_bddBelow h.bddBelow

theorem variationalEigenvalueAt_translate
    (hγ : P.γ = Q.γ) (σ : ℝ)
    (henergy : ∀ u, Q.a u u = P.a u u + σ * ‖P.γ u‖ ^ 2)
    (k : ValidVariationalIndex P) :
    variationalEigenvalueAt Q ⟨k.val, k.property.translate hγ σ henergy⟩ =
      variationalEigenvalueAt P k + σ := by
  unfold variationalEigenvalueAt
  rw [variationalMinMaxSet_translate hγ σ henergy]
  exact ((OrderIso.addRight σ).map_csInf' k.property.nonempty k.property.bddBelow).symm

end TranslatingLevels

section Spectrum

variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

def variationalSolutionSpace (P : VariationalEigenproblem V W) (lam : ℝ) : Submodule ℝ V where
  carrier := {u | ∀ v : V, P.a u v = lam * inner ℝ (P.γ u) (P.γ v)}
  zero_mem' := by simp
  add_mem' := by
    intro u w hu hw v
    simp only [Set.mem_ofPred_eq] at hu hw
    simp [map_add, inner_add_left, hu v, hw v, mul_add]
  smul_mem' := by
    intro c u hu v
    simp only [Set.mem_ofPred_eq] at hu
    simp [map_smul, real_inner_smul_left, hu v, mul_left_comm]

def variationalEigenspace (P : VariationalEigenproblem V W) (lam : ℝ) : Submodule ℝ W :=
  (variationalSolutionSpace P lam).map P.γ.toLinearMap

theorem isVariationalEigenvalue_iff_eigenspace_ne_bot
    (P : VariationalEigenproblem V W) (lam : ℝ) :
    (∃ u, P.IsEigenpair lam u) ↔ variationalEigenspace P lam ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨u, hu, heq⟩
    exact ⟨P.γ u, ⟨u, heq, rfl⟩, hu⟩
  · rintro ⟨_, ⟨u, heq, rfl⟩, hu⟩
    exact ⟨u, hu, heq⟩

structure VariationalSpectralTheorem (P : VariationalEigenproblem V W) : Prop where
  realized : ∀ k : ValidVariationalIndex P,
    ∃ u : V, P.IsEigenpair (variationalEigenvalueAt P k) u
  complete : ∀ (lam : ℝ) (u : V), P.IsEigenpair lam u →
    ∃ k : ValidVariationalIndex P, variationalEigenvalueAt P k = lam
  multiplicity_correct : ∀ lam : ℝ,
    Module.rank ℝ (variationalEigenspace P lam) =
      Cardinal.lift.{v} (Cardinal.mk {k : ValidVariationalIndex P // variationalEigenvalueAt P k = lam})

theorem VariationalSpectralTheorem.ofRayleighBounds
    (P : VariationalEigenproblem V W) (e : ValidVariationalIndex P → ℝ)
    (lower : ∀ (k : ValidVariationalIndex P) (L : AdmissibleVariationalSubspace P k.val),
      ∃ u : L.carrier, u ≠ 0 ∧ e k ≤ variationalRayleighQuotient P (u : V))
    (upper : ∀ k : ValidVariationalIndex P, ∃ L : AdmissibleVariationalSubspace P k.val,
      ∀ u : L.carrier, u ≠ 0 → variationalRayleighQuotient P (u : V) ≤ e k)
    (realized : ∀ k, ∃ u, P.IsEigenpair (e k) u)
    (complete : ∀ lam u, P.IsEigenpair lam u → ∃ k, e k = lam)
    (multiplicity : ∀ lam, Module.rank ℝ (variationalEigenspace P lam) =
      Cardinal.lift.{v} (Cardinal.mk {k : ValidVariationalIndex P // e k = lam})) :
    VariationalSpectralTheorem P := by
  have he : variationalEigenvalueAt P = e :=
    funext fun k => variationalEigenvalueAt_eq_of_bounds P k (e k) (lower k) (upper k)
  exact ⟨by rwa [he], by rwa [he], by rwa [he]⟩

end Spectrum

namespace CompactVariationalEigenproblem

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

theorem mem_variationalEigenspace_iff (lam : ℝ) (w : W) :
    w ∈ variationalEigenspace P.toVariationalEigenproblem lam ↔ w = lam • P.massOperator w := by
  by_cases hw : w = 0
  · simp [hw]
  constructor
  · rintro ⟨u, heq, rfl⟩
    exact P.eigenpair_massOperator ⟨hw, heq⟩
  · intro heq
    have himage : P.γ (lam • P.massSolution w) = w := by
      simpa [massOperator] using heq.symm
    exact ⟨lam • P.massSolution w, (P.eigenpair_of_massOperator hw heq).2, himage⟩

theorem variationalEigenspace_eq_eigenspace (lam : ℝ) (h : lam ≠ 0) :
    variationalEigenspace P.toVariationalEigenproblem lam =
      Module.End.eigenspace P.massOperator.toLinearMap lam⁻¹ := by
  ext w
  rw [P.mem_variationalEigenspace_iff, Module.End.mem_eigenspace_iff]
  change w = lam • P.massOperator w ↔ P.massOperator w = lam⁻¹ • w
  constructor
  · intro hw
    calc
      P.massOperator w = (lam⁻¹ * lam) • P.massOperator w := by rw [inv_mul_cancel₀ h, one_smul]
      _ = lam⁻¹ • w := by rw [← smul_smul, ← hw]
  · intro hw
    calc
      w = (lam * lam⁻¹) • w := by rw [mul_inv_cancel₀ h, one_smul]
      _ = lam • P.massOperator w := by rw [← smul_smul, ← hw]

theorem variationalEigenspace_finite (lam : ℝ) (h : lam ≠ 0) :
    FiniteDimensional ℝ (variationalEigenspace P.toVariationalEigenproblem lam) := by
  rw [P.variationalEigenspace_eq_eigenspace lam h]
  exact ContinuousLinearMap.finite_dimensional_eigenspace P.massOperator_compact _ (inv_ne_zero h)

theorem massOperator_eigenspaces_orthogonalComplement :
    (⨆ μ, Module.End.eigenspace P.massOperator.toLinearMap μ)ᗮ = ⊥ :=
  P.massOperator.orthogonalComplement_iSup_eigenspaces_eq_bot
    P.massOperator_compact P.massOperator_symmetric

theorem validIndex_of_admissibleSubspace (k : SpectralIndex)
    (h : Nonempty (AdmissibleVariationalSubspace P.toVariationalEigenproblem k)) :
    IsValidVariationalIndex P.toVariationalEigenproblem k := by
  apply IsValidVariationalIndex.of_lowerBound _ _ h 0
  intro u _
  obtain ⟨c, hc, hcoercive⟩ := P.a_coercive
  exact div_nonneg ((mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).trans
    (hcoercive u)) (sq_nonneg _)

end CompactVariationalEigenproblem

namespace CompactVariationalEigenproblem

variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

def spectralBand (s : Set ℝ) : Submodule ℝ V :=
  ⨆ t : s, variationalSolutionSpace P.toVariationalEigenproblem t.val

theorem solution_le_band {r : ℝ} {s : Set ℝ} (h : r ∈ s) :
    variationalSolutionSpace P.toVariationalEigenproblem r ≤ P.spectralBand s :=
  le_iSup (fun t : s => variationalSolutionSpace P.toVariationalEigenproblem t.val) ⟨r,h⟩

theorem band_mono {s t : Set ℝ} (h : s ⊆ t) :
    P.spectralBand s ≤ P.spectralBand t :=
  iSup_le (fun r => P.solution_le_band (h r.property))

theorem energy_nonneg (x : V) : 0 ≤ P.a x x := by
  obtain ⟨c, hc, h⟩ := P.a_coercive
  exact (mul_nonneg (mul_nonneg hc.le (norm_nonneg x)) (norm_nonneg x)).trans (h x)

theorem energy_pos {x : V} (hx : x ≠ 0) : 0 < P.a x x := by
  obtain ⟨c, hc, h⟩ := P.a_coercive
  have hn := norm_pos_iff.mpr hx
  exact (mul_pos (mul_pos hc hn) hn).trans_le (h x)

theorem mass_orthogonal {r t : ℝ} (hr : r ≠ t) {x y : V}
    (hx : x ∈ variationalSolutionSpace P.toVariationalEigenproblem r)
    (hy : y ∈ variationalSolutionSpace P.toVariationalEigenproblem t) :
    inner ℝ (P.γ x) (P.γ y) = 0 := by
  have he : r * inner ℝ (P.γ x) (P.γ y) = t * inner ℝ (P.γ x) (P.γ y) := by
    calc
      _ = P.a x y := (hx y).symm
      _ = P.a y x := P.a_symmetric x y
      _ = t * inner ℝ (P.γ y) (P.γ x) := hy x
      _ = _ := by rw [real_inner_comm]
  exact (mul_eq_zero.mp (show (r-t) * inner ℝ (P.γ x) (P.γ y) = 0 by
    rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hr)

theorem band_bound {s : Set ℝ} {r : ℝ} (hs : ∀ t ∈ s, t ≤ r)
    {x : V} (hx : x ∈ P.spectralBand s) : P.a x x ≤ r * ‖P.γ x‖ ^ 2 := by
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun t : s => variationalSolutionSpace P.toVariationalEigenproblem t.val) x).mp hx
  simp only [Finsupp.sum]
  rw [← real_inner_self_eq_norm_sq, map_sum P.a, sum_apply,
    map_sum P.γ, sum_inner, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have eq : P.a (f i) (∑ j ∈ f.support, f j) =
      i.val * inner ℝ (P.γ (f i)) (P.γ (∑ j ∈ f.support, f j)) := hf i _
  rw [eq, map_sum]
  apply mul_le_mul_of_nonneg_right (hs i i.property)
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
  · exact sq_nonneg _
  · intro j _ hji
    exact P.mass_orthogonal (fun hij => hji (Subtype.ext hij.symm)) (hf i) (hf j)

theorem band_finite {s : Set ℝ} {r : ℝ} (hs : ∀ t ∈ s, t ≤ r) :
    FiniteDimensional ℝ (P.spectralBand s) := by
  obtain ⟨c, hc, h⟩ := P.a_coercive
  let A := P.spectralBand s
  let f := P.γ.comp A.subtypeL
  have hpos : 0 ≤ max r 0 / c := div_nonneg (le_max_right _ _) hc.le
  have ha : AntilipschitzWith ⟨Real.sqrt (max r 0 / c), Real.sqrt_nonneg _⟩ f := by
    apply f.antilipschitz_of_bound
    intro x
    change ‖(x : V)‖ ≤ Real.sqrt (max r 0 / c) * ‖P.γ x‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hpos, div_mul_eq_mul_div, le_div_iff₀ hc]
    calc
      _ = c * ‖(x : V)‖ * ‖(x : V)‖ := by ring
      _ ≤ P.a x x := h x
      _ ≤ r * ‖P.γ x‖ ^ 2 := P.band_bound hs x.property
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hf : IsCompactOperator f := P.γ_compact.comp_clm A.subtypeL
  apply FiniteDimensional.of_totallyBounded_nhds_zero ℝ (Metric.closedBall_mem_nhds 0 zero_lt_one)
  apply (totallyBounded_image_iff (ha.isUniformInducing f.uniformContinuous)).mp
  exact (hf.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure

theorem band_mass_ne {s : Set ℝ} {r : ℝ} (hs : ∀ t ∈ s, t ≤ r)
    {x : V} (hx : x ∈ P.spectralBand s) (hne : x ≠ 0) : P.γ x ≠ 0 := by
  intro h
  have hlt := (P.energy_pos hne).trans_le (P.band_bound hs hx)
  simp [h] at hlt

theorem band_finite_le (r : ℝ) : FiniteDimensional ℝ (P.spectralBand (Iic r)) :=
  P.band_finite (r := r) (fun _ h => h)

theorem band_finite_lt (r : ℝ) : FiniteDimensional ℝ (P.spectralBand (Iio r)) :=
  P.band_finite (r := r) (fun _ h => le_of_lt h)


theorem lower_band_gap (r : ℝ) :
    ∃ b < r, P.spectralBand (Iio r) ≤ P.spectralBand (Iic b) := by
  have hfg := (Submodule.fg_iff_compact _).mp
    (Module.Finite.iff_fg.mp (P.band_finite_lt r))
  obtain ⟨F, hF⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hfg
    (fun i : Iio r => variationalSolutionSpace P.toVariationalEigenproblem i.val) le_rfl
  by_cases hne : F.Nonempty
  · obtain ⟨i, _, hi⟩ := F.exists_max_image (fun t => t.val) hne
    exact ⟨i, i.property, hF.trans (iSup_le fun j => iSup_le fun hj =>
      P.solution_le_band (hi j hj))⟩
  · refine ⟨r-1, sub_lt_self r one_pos, hF.trans ?_⟩
    exact iSup_le fun i => iSup_le fun hi => (hne ⟨i,hi⟩).elim

theorem solution_mass_ne {t : ℝ} {x : V}
    (hx : x ∈ variationalSolutionSpace P.toVariationalEigenproblem t)
    (hne : x ≠ 0) : P.γ x ≠ 0 :=
  P.band_mass_ne (s := Iic t) (r := t) (fun _ h => h)
    (P.solution_le_band (show t ∈ Iic t from self_mem_Iic) hx) hne

theorem band_jump (r : ℝ) :
    Module.finrank ℝ (P.spectralBand (Iic r)) =
      Module.finrank ℝ (P.spectralBand (Iio r)) +
      Module.finrank ℝ (variationalEigenspace P.toVariationalEigenproblem r) := by
  let A := P.spectralBand (Iio r)
  let B := variationalSolutionSpace P.toVariationalEigenproblem r
  have hB : B ≤ P.spectralBand (Iic r) := P.solution_le_band (show r ∈ Iic r from self_mem_Iic)
  let _ := P.band_finite_le r
  let _ : FiniteDimensional ℝ A := P.band_finite_lt r
  let _ : FiniteDimensional ℝ B := Submodule.finiteDimensional_of_le hB
  have heq : P.spectralBand (Iic r) = A ⊔ B := by
    apply le_antisymm
    · apply iSup_le
      intro i
      rcases (show i.val ≤ r from i.property).lt_or_eq with hi|hi
      · exact (P.solution_le_band (show i.val ∈ Iio r from hi)).trans le_sup_left
      · rw [hi]
        exact le_sup_right
    · exact sup_le (P.band_mono Iio_subset_Iic_self) hB
  have hz : A ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    obtain ⟨b,hb,h⟩ := P.lower_band_gap r
    have hle := P.band_bound (s := Iic b) (r := b) (fun _ h => h) (h hx.1)
    have hxx : P.a x x = r * inner ℝ (P.γ x) (P.γ x) := hx.2 x
    rw [hxx, real_inner_self_eq_norm_sq] at hle
    have hp := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (P.solution_mass_ne hx.2 hne))
    exact (mul_lt_mul_of_pos_right hb hp).not_ge hle
  let f := P.γ.toLinearMap.comp B.subtype
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    by_contra hne
    exact P.solution_mass_ne x.property (mt Submodule.coe_eq_zero.mp hne) hx
  have hdim := LinearMap.finrank_range_of_inj hinj
  unfold f at hdim
  rw [LinearMap.range_comp, Submodule.range_subtype] at hdim
  rw [heq]
  have he := A.finrank_sup_add_finrank_inf_eq B
  rw [hz, finrank_bot, add_zero] at he
  exact he.trans (congrArg (Module.finrank ℝ A + ·) hdim.symm)

theorem solution_finite (r : ℝ) :
    FiniteDimensional ℝ (variationalSolutionSpace P.toVariationalEigenproblem r) := by
  let _ := P.band_finite_le r
  exact Submodule.finiteDimensional_of_le (P.solution_le_band (show r ∈ Iic r from self_mem_Iic))

theorem mass_finite (r : ℝ) :
    FiniteDimensional ℝ (variationalEigenspace P.toVariationalEigenproblem r) := by
  let _ := P.solution_finite r
  unfold variationalEigenspace
  infer_instance
end CompactVariationalEigenproblem

namespace CompactVariationalEigenproblem

variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

theorem positive_norm_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E)
    (hcompact : IsCompactOperator T) (hsymm : T.IsSymmetric)
    (hpos : ∀ x, 0 ≤ inner ℝ (T x) x) (hnorm : 0 < ‖T‖) :
    ∃ x : E, x ≠ 0 ∧ T x = ‖T‖ • x := by
  have : Nontrivial E := by
    by_contra! h
    have hz : T = 0 := by ext; exact Subsingleton.elim _ _
    simp [hz] at hnorm
  have hspec : ‖T‖ ∈ spectrum ℝ T := by
    by_contra h
    have hr : algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
      simpa [spectrum] using h
    obtain ⟨ε, he, hb⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet hr
    have hh : ‖T‖ ≤ ‖T‖ - ε := by
      refine (T.norm_eq_iSup_rayleighQuotient hsymm).trans_le (ciSup_le ?_)
      intro x
      have ha : 0 ≤ T.rayleighQuotient x := div_nonneg (hpos x) (sq_nonneg _)
      rw [abs_of_nonneg ha]
      exact hb x
    exact (sub_lt_self _ he).not_ge hh
  obtain ⟨x,hx⟩ :=
    ((hcompact.hasEigenvalue_iff_mem_spectrum hnorm.ne').mpr hspec).exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

def massBand (r : ℝ) : Submodule ℝ W :=
  (P.spectralBand (Iic r)).map P.γ.toLinearMap

theorem massBand_finite (r : ℝ) : FiniteDimensional ℝ (P.massBand r) := by
  let _ := P.band_finite_le r
  unfold massBand
  infer_instance

theorem massBand_invariant (r : ℝ) {w : W} (hw : w ∈ P.massBand r) :
    P.massOperator w ∈ P.massBand r := by
  obtain ⟨x,hx,rfl⟩ := hw
  change P.massOperator (P.γ x) ∈ P.massBand r
  refine Submodule.iSup_induction
    (fun i : Iic r => variationalSolutionSpace P.toVariationalEigenproblem i.val)
    (motive := fun x => P.massOperator (P.γ x) ∈ P.massBand r) hx ?_ ?_ ?_
  · intro i y hy
    by_cases h : P.γ y = 0
    · simp [h]
    have he := P.eigenpair_massOperator (lam := i.val) (u := y) ⟨h,hy⟩
    have hn : i.val ≠ 0 := by intro h0; rw [h0, zero_smul] at he; exact h he
    have he' : P.massOperator (P.γ y) = i.val⁻¹ • P.γ y :=
      (inv_smul_eq_iff₀ hn).mpr he |>.symm
    rw [he']
    exact (P.massBand r).smul_mem _ ⟨y, P.solution_le_band i.property hy, rfl⟩
  · simp
  · intro x y hx hy
    rw [map_add, map_add]
    exact (P.massBand r).add_mem hx hy

theorem high_invariant (r : ℝ) :
    ∀ w ∈ (P.massBand r)ᗮ, P.massOperator w ∈ (P.massBand r)ᗮ := by
  intro w hw
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro z hz
  exact (P.massOperator_symmetric z w).symm.trans (hw _ (P.massBand_invariant r hz))

theorem complement_estimate (r : ℝ) :
    ∃ b : ℝ, r < b ∧ 0 < b ∧ ∀ w ∈ (P.massBand r)ᗮ,
      b * inner ℝ w (P.massOperator w) ≤ ‖w‖ ^ 2 := by
  let H := (P.massBand r)ᗮ
  let T : H →L[ℝ] H := P.massOperator.restrict (P.high_invariant r)
  have hn : ∃ b : ℝ, r < b ∧ 0 < b ∧ b * ‖T‖ ≤ 1 := by
    by_cases hz : ‖T‖ = 0
    · exact ⟨max r 0 + 1, by linarith [le_max_left r 0], by linarith [le_max_right r 0],
        by simp [hz]⟩
    have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hz)
    have hc : IsCompactOperator T := P.massOperator_compact.restrict' (P.high_invariant r)
    have hs : T.IsSymmetric := P.massOperator_symmetric.restrict_invariant (P.high_invariant r)
    obtain ⟨x, hx, he⟩ := positive_norm_eigenvector T hc hs
      (fun x => P.massOperator_nonneg x) hpos
    refine ⟨‖T‖⁻¹, ?_, inv_pos.mpr hpos, (inv_mul_cancel₀ hz).le⟩
    by_contra! hle
    have he' : P.massOperator (x : W) = ‖T‖ • (x : W) :=
      congrArg (fun z : H => (z : W)) he
    have hm : (x : W) ∈ variationalEigenspace P.toVariationalEigenproblem ‖T‖⁻¹ := by
      rw [P.mem_variationalEigenspace_iff, he', inv_smul_smul₀ hz]
    have hlow : (x : W) ∈ P.massBand r := by
      obtain ⟨y,hy,heq⟩ := hm
      exact ⟨y,P.solution_le_band (show ‖T‖⁻¹ ∈ Iic r from hle) hy,heq⟩
    exact hx (Submodule.coe_eq_zero.mp
      (Submodule.disjoint_def.mp (P.massBand r).orthogonal_disjoint _ hlow x.property))
  obtain ⟨b,hb,hp,hn⟩ := hn
  refine ⟨b,hb,hp,?_⟩
  intro w hw
  have hTw : ‖P.massOperator w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm ⟨w,hw⟩
  rw [real_inner_comm]
  calc
    _ ≤ b * (‖P.massOperator w‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hp.le
    _ ≤ b * (‖T‖ * ‖w‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTw (norm_nonneg _)) hp.le
    _ = b * ‖T‖ * ‖w‖ ^ 2 := by ring
    _ ≤ ‖w‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hn

theorem complement_gap (r : ℝ) :
    ∃ b : ℝ, r < b ∧ ∀ x : V, P.γ x ∈ (P.massBand r)ᗮ →
      b * ‖P.γ x‖ ^ 2 ≤ P.a x x := by
  obtain ⟨b,hb,hp,he⟩ := P.complement_estimate r
  refine ⟨b,hb,?_⟩
  intro x hx
  have ha := P.energy_nonneg (x - b • P.massSolution (P.γ x))
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    P.a_symmetric x (P.massSolution (P.γ x)), P.massSolution_spec, real_inner_self_eq_norm_sq] at ha
  have hh : b * inner ℝ (P.γ x) (P.γ (P.massSolution (P.γ x))) ≤ ‖P.γ x‖ ^ 2 := he _ hx
  linarith only [ha, mul_le_mul_of_nonneg_left hh hp.le]

end CompactVariationalEigenproblem

section Levels
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : VariationalEigenproblem V W)

theorem admissible_inside (A : Submodule ℝ V) [FiniteDimensional ℝ A]
    (hA : ∀ x ∈ A, x ≠ 0 → P.γ x ≠ 0) (k : SpectralIndex)
    (hk : k.val ≤ Module.finrank ℝ A) :
    ∃ L : AdmissibleVariationalSubspace P k, L.carrier ≤ A := by
  have hd : Module.finrank ℝ (Fin k.val → ℝ) ≤ Module.finrank ℝ A := by
    rwa [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  let g := A.subtype.comp f
  have hgi : Function.Injective g := A.subtype_injective.comp hf
  have hdim : Module.finrank ℝ (LinearMap.range g) = k.val := by
    rw [LinearMap.finrank_range_of_inj hgi, Module.finrank_pi, Fintype.card_fin]
  have hle : LinearMap.range g ≤ A := by
    rintro _ ⟨x,rfl⟩
    exact (f x).property
  exact ⟨⟨LinearMap.range g, Module.finBasisOfFinrankEq ℝ _ hdim,
    fun x hx => hA x (hle x.property) (mt Submodule.coe_eq_zero.mp hx)⟩,hle⟩

theorem variationalEigenvalueAt_mono (i j : ValidVariationalIndex P)
    (hij : i.val ≤ j.val) : variationalEigenvalueAt P i ≤ variationalEigenvalueAt P j := by
  apply le_csInf j.property.nonempty
  rintro _ ⟨L,rfl⟩
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  have hd : i.val.val ≤ Module.finrank ℝ L.carrier := by
    rw [Module.finrank_eq_card_basis L.basis, Fintype.card_fin]
    exact hij
  obtain ⟨M,hM⟩ := admissible_inside P L.carrier
    (fun x hx hn => L.gamma_ne_zero ⟨x,hx⟩ (mt (congrArg Subtype.val) hn)) i.val hd
  refine (csInf_le i.property.bddBelow ⟨M,rfl⟩).trans ?_
  apply csSup_le M.rayleigh_nonempty
  rintro _ ⟨u,hu,rfl⟩
  exact le_csSup L.rayleigh_bddAbove
    ⟨⟨u,hM u.property⟩, fun h => hu (Subtype.ext (congrArg (fun y : L.carrier => (y : V)) h)),rfl⟩
end Levels

namespace CompactVariationalEigenproblem

variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

def countLE (r : ℝ) : ℕ := Module.finrank ℝ (P.spectralBand (Iic r))
def countLT (r : ℝ) : ℕ := Module.finrank ℝ (P.spectralBand (Iio r))

theorem band_trial {r : ℝ} {k : SpectralIndex} (h : k.val ≤ P.countLE r) :
    ∃ L : AdmissibleVariationalSubspace P.toVariationalEigenproblem k,
      variationalSubspaceSup P.toVariationalEigenproblem k L ≤ r := by
  let _ := P.band_finite_le r
  obtain ⟨L,hL⟩ := admissible_inside P.toVariationalEigenproblem (P.spectralBand (Iic r))
    (fun _ hx hn => P.band_mass_ne (r := r) (fun _ h => h) hx hn) k h
  refine ⟨L,csSup_le L.rayleigh_nonempty ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have hp := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (L.gamma_ne_zero u hu))
  exact (div_le_iff₀ hp).mpr (P.band_bound (s := Iic r) (r := r) (fun _ h => h) (hL u.property))

theorem valid_of_count {r : ℝ} {k : SpectralIndex} (h : k.val ≤ P.countLE r) :
    IsValidVariationalIndex P.toVariationalEigenproblem k :=
  P.validIndex_of_admissibleSubspace k ⟨(P.band_trial h).choose⟩

theorem level_gt (k : ValidVariationalIndex P.toVariationalEigenproblem)
    (r : ℝ) (h : P.countLE r < k.val.val) :
    r < variationalEigenvalueAt P.toVariationalEigenproblem k := by
  let _ := P.massBand_finite r
  let _ := P.band_finite_le r
  obtain ⟨b,hb,hgap⟩ := P.complement_gap r
  refine hb.trans_le (le_csInf k.property.nonempty ?_)
  rintro _ ⟨L,rfl⟩
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  let f := (P.massBand r).orthogonalProjectionOnto.toLinearMap.comp L.massMap
  have hd : Module.finrank ℝ (P.massBand r) < Module.finrank ℝ L.carrier := by
    rw [Module.finrank_eq_card_basis L.basis, Fintype.card_fin]
    exact lt_of_le_of_lt (Submodule.finrank_map_le _ _) h
  obtain ⟨u,hu,hne⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hd)
  have ho : P.γ u ∈ (P.massBand r)ᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hu
  have hp := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (L.gamma_ne_zero u hne))
  exact ((le_div_iff₀ hp).mpr (hgap u ho)).trans
    (le_csSup L.rayleigh_bddAbove ⟨u,hne,rfl⟩)

theorem level_le_iff (k : ValidVariationalIndex P.toVariationalEigenproblem) (r : ℝ) :
    variationalEigenvalueAt P.toVariationalEigenproblem k ≤ r ↔ k.val.val ≤ P.countLE r := by
  constructor
  · exact fun h => le_of_not_gt (fun h' => (P.level_gt k r h').not_ge h)
  · intro h
    obtain ⟨L,hL⟩ := P.band_trial h
    exact (csInf_le k.property.bddBelow ⟨L,rfl⟩).trans hL

theorem level_lt_iff (k : ValidVariationalIndex P.toVariationalEigenproblem) (r : ℝ) :
    variationalEigenvalueAt P.toVariationalEigenproblem k < r ↔ k.val.val ≤ P.countLT r := by
  constructor
  · intro h
    let _ := P.band_finite_lt r
    exact ((P.level_le_iff k _).mp le_rfl).trans (Submodule.finrank_mono
      (P.band_mono (Iic_subset_Iio.mpr h)))
  · intro h
    obtain ⟨b,hb,hsub⟩ := P.lower_band_gap r
    let _ := P.band_finite_le b
    exact ((P.level_le_iff k b).mpr (h.trans (Submodule.finrank_mono hsub))).trans_lt hb

theorem level_eq_iff (k : ValidVariationalIndex P.toVariationalEigenproblem) (r : ℝ) :
    variationalEigenvalueAt P.toVariationalEigenproblem k = r ↔
      P.countLT r < k.val.val ∧ k.val.val ≤ P.countLE r := by
  rw [← not_le, ← P.level_lt_iff, ← P.level_le_iff, not_lt, and_comm, le_antisymm_iff]

end CompactVariationalEigenproblem

namespace CompactVariationalEigenproblem

variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

theorem level_multiplicity (r : ℝ) :
    Module.rank ℝ (variationalEigenspace P.toVariationalEigenproblem r) =
      Cardinal.lift.{v} (Cardinal.mk {k : ValidVariationalIndex P.toVariationalEigenproblem //
        variationalEigenvalueAt P.toVariationalEigenproblem k = r}) := by
  let _ := P.mass_finite r
  let n := Module.finrank ℝ (variationalEigenspace P.toVariationalEigenproblem r)
  have hj : P.countLE r = P.countLT r + n := P.band_jump r
  let F := {k : ValidVariationalIndex P.toVariationalEigenproblem //
    variationalEigenvalueAt P.toVariationalEigenproblem k = r}
  let index (i : Fin n) : SpectralIndex := ⟨P.countLT r + i.val + 1, Nat.succ_pos _⟩
  have hi (i : Fin n) : P.countLT r < (index i).val ∧ (index i).val ≤ P.countLE r := by
    change P.countLT r < P.countLT r + i.val + 1 ∧ P.countLT r + i.val + 1 ≤ P.countLE r
    omega
  let f : Fin n → F := fun i =>
    ⟨⟨index i,P.valid_of_count (hi i).2⟩,(P.level_eq_iff _ r).mpr (hi i)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j heq
      have h : P.countLT r + i.val + 1 = P.countLT r + j.val + 1 :=
        congrArg (fun z : F => z.val.val.val) heq
      exact Fin.ext (by omega)
    · intro z
      obtain ⟨hl,hu⟩ := (P.level_eq_iff z.val r).mp z.property
      let i : Fin n := ⟨z.val.val.val - P.countLT r - 1, by omega⟩
      refine ⟨i, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change P.countLT r + (z.val.val.val - P.countLT r - 1) + 1 = z.val.val.val
      omega
  have he : Cardinal.mk F = (n : Cardinal) :=
    (Cardinal.mk_congr (Equiv.ofBijective f hf).symm).trans (Cardinal.mk_fin n)
  rw [← Module.finrank_eq_rank, he, Cardinal.lift_natCast]

theorem eigen_iff_positive_jump (r : ℝ) :
    (∃ u, P.IsEigenpair r u) ↔ P.countLT r < P.countLE r := by
  let _ := P.mass_finite r
  have hj : P.countLE r = P.countLT r +
      Module.finrank ℝ (variationalEigenspace P.toVariationalEigenproblem r) :=
    P.band_jump r
  change (∃ u, P.toVariationalEigenproblem.IsEigenpair r u) ↔ _
  rw [isVariationalEigenvalue_iff_eigenspace_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot, ← Module.finrank_pos_iff (R := ℝ), hj]
  omega

/-- The numbered spectral theorem, including finite rank and a nontrivial mass kernel. -/
theorem spectralTheorem : VariationalSpectralTheorem P.toVariationalEigenproblem := by
  refine ⟨?_,?_,P.level_multiplicity⟩
  · intro k
    obtain ⟨hl,hu⟩ := (P.level_eq_iff k _).mp rfl
    exact (P.eigen_iff_positive_jump _).mpr (hl.trans_le hu)
  · intro r x hx
    have h := (P.eigen_iff_positive_jump r).mp ⟨x,hx⟩
    let i : SpectralIndex := ⟨P.countLT r + 1,Nat.succ_pos _⟩
    have hu : i.val ≤ P.countLE r := h
    exact ⟨⟨i,P.valid_of_count hu⟩,(P.level_eq_iff _ r).mpr ⟨Nat.lt_succ_self _,hu⟩⟩

theorem minmax_attained (k : ValidVariationalIndex P.toVariationalEigenproblem) :
    ∃ L : AdmissibleVariationalSubspace P.toVariationalEigenproblem k.val,
      variationalSubspaceSup P.toVariationalEigenproblem k.val L =
        variationalEigenvalueAt P.toVariationalEigenproblem k := by
  obtain ⟨L,hL⟩ := P.band_trial ((P.level_le_iff k _).mp le_rfl)
  exact ⟨L,le_antisymm hL (csInf_le k.property.bddBelow ⟨L,rfl⟩)⟩

end CompactVariationalEigenproblem

/-- Compactness yields an arbitrarily small relative bound against an injective map. -/
theorem compact_estimate {H E F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : H →L[ℝ] E) (J : H →L[ℝ] F)
    (hK : IsCompactOperator K) (hJ : Function.Injective J) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖K x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 + C * ‖J x‖ ^ 2 := by
  let A := K.adjoint.comp K
  have hc : IsCompactOperator A := hK.clm_comp K.adjoint
  obtain ⟨S,hS,hs⟩ := hc.image_closedBall_subset_compact (f := A.toLinearMap) 1
  let U (y : F) := Metric.ball (J.adjoint y) (ε / 2)
  have cover : S ⊆ ⋃ y, U y := by
    intro x _
    have hx : x ∈ closure (LinearMap.range J.adjoint.toLinearMap : Set H) := by
      change x ∈ (LinearMap.range J.adjoint.toLinearMap).topologicalClosure
      rw [← J.orthogonal_ker, LinearMap.ker_eq_bot.mpr (show Function.Injective J.toLinearMap from hJ)]
      simp
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
    exact mem_iUnion.mpr ⟨y,hy⟩
  obtain ⟨s,hsub⟩ := hS.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  let M := ∑ y ∈ s, ‖y‖
  refine ⟨M^2 / (2*ε),by positivity,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have ht : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn.ne']
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hsub (hs ⟨_,ht,rfl⟩))
  obtain ⟨hys,hy⟩ := mem_iUnion.mp hy
  have hd : ‖‖x‖⁻¹ • A x - J.adjoint y‖ < ε / 2 := by
    change A (‖x‖⁻¹ • x) ∈ Metric.ball _ _ at hy
    rwa [Metric.mem_ball, dist_eq_norm, map_smul] at hy
  have h1 := (real_inner_le_norm _ x).trans (mul_le_mul_of_nonneg_right hd.le hn.le)
  rw [inner_sub_left,real_inner_smul_left, J.adjoint_inner_left] at h1
  have ha : inner ℝ (A x) x = ‖K x‖ ^ 2 :=
    (K.adjoint_inner_left x (K x)).trans (real_inner_self_eq_norm_sq _)
  rw [ha, ← div_eq_inv_mul] at h1
  have h2 : inner ℝ y (J x) ≤ M * ‖J x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun y => ‖y‖) (fun _ _ => norm_nonneg _) hys) (norm_nonneg _))
  have h3 := (div_le_iff₀ hn).mp ((sub_le_iff_le_add.mp h1).trans (add_le_add_right h2 _))
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h3 he.le, sq_nonneg (ε * ‖x‖ - M * ‖J x‖)]

theorem VariationalSpectralTheorem.some_iff {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {P : VariationalEigenproblem V W} (h : VariationalSpectralTheorem P) (r : ℝ) :
    (∃ k, variationalEigenvalue P k = some r) ↔ ∃ x, P.IsEigenpair r x := by
  classical
  constructor
  · rintro ⟨k,hk⟩
    unfold variationalEigenvalue at hk
    split at hk
    · rename_i hv
      rw [← Option.some.inj hk]
      exact h.realized ⟨k,hv⟩
    · contradiction
  · rintro ⟨x,hx⟩
    obtain ⟨k,hk⟩ := h.complete r x hx
    exact ⟨k.val,by rw [variationalEigenvalue,dif_pos k.property,hk]⟩

namespace CompactVariationalEigenproblem

variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

theorem mass_eigenspaces_dense :
    (⨆ r : ℝ, variationalEigenspace P.toVariationalEigenproblem r).topologicalClosure =
      (LinearMap.range P.γ.toLinearMap).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure]
  congr 1
  apply le_antisymm
  · intro w hw
    have hz : P.massOperator w = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← P.massOperator_eigenspaces_orthogonalComplement]
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.iSup_induction _ (motive := fun y => inner ℝ y (P.massOperator w) = 0)
        hy ?_ (inner_zero_left _) ?_
      · intro t z hz
        refine (P.massOperator_symmetric z w).symm.trans ?_
        change inner ℝ (P.massOperator z) w = 0
        have he : P.massOperator z = t • z := Module.End.mem_eigenspace_iff.mp hz
        rw [he,real_inner_smul_left]
        by_cases h : t = 0
        · rw [h,zero_mul]
        have hm : z ∈ variationalEigenspace P.toVariationalEigenproblem t⁻¹ := by
          rw [P.variationalEigenspace_eq_eigenspace _ (inv_ne_zero h),inv_inv]
          exact hz
        rw [((Submodule.mem_orthogonal _ _).mp hw z (le_iSup
          (fun r => variationalEigenspace P.toVariationalEigenproblem r) t⁻¹ hm)),mul_zero]
      · intro x y hx hy
        rw [inner_add_left,hx,hy,add_zero]
    have hs : P.massSolution w = 0 := by
      by_contra hn
      have h := P.energy_pos hn
      rw [P.massSolution_spec] at h
      change 0 < inner ℝ w (P.massOperator w) at h
      simp [hz] at h
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨x,rfl⟩
    change inner ℝ w (P.γ x) = 0
    rw [← P.massSolution_spec,hs,map_zero]
    rfl
  · apply Submodule.orthogonal_le
    apply iSup_le
    rintro r _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩

end CompactVariationalEigenproblem
