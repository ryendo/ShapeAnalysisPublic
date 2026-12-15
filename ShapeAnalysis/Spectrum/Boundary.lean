import ShapeAnalysis.Spectrum.SpecGeo

/-! Min-max levels for four boundary conditions. All indices in this module
are positive, so the constant Neumann mode occurs at index one. -/
open SpectralGeometry Set
noncomputable section
namespace ShapeAnalysis.Boundary
variable {d : ℕ} (Ω : EuclideanDomain d) [S : InteriorSobolevRealization Ω]

def neumann (k : SpectralIndex) :=
  variationalEigenvalueAt (neumannVariationalProblem Ω) ⟨k, Neumann.valid Ω k⟩

theorem neumann_mono : Monotone (neumann Ω) :=
  fun i j h => variationalEigenvalueAt_mono _ ⟨i, Neumann.valid Ω i⟩
    ⟨j, Neumann.valid Ω j⟩ h

theorem neumann_first : neumann Ω 1 = 0 := by
  have h := (Neumann.first Ω).1
  change variationalEigenvalue (neumannVariationalProblem Ω) 1 = some 0 at h
  rw [variationalEigenvalue, dif_pos (Neumann.valid Ω 1)] at h
  exact Option.some.inj h

theorem neumann_attained [HasRellichCompactEmbedding Ω] (k : SpectralIndex) :
    ∃ u, IsNeumannEigenpair Ω (neumann Ω k) u := by
  obtain ⟨r,he,u,hu⟩ := (Neumann.spectralTheorem Ω).some_at (Neumann.valid Ω k)
  rw [variationalEigenvalue, dif_pos (Neumann.valid Ω k)] at he
  exact ⟨u, by unfold neumann; rw [Option.some.inj he]; exact hu⟩

/-- Any essential constraint imposed by a linear boundary observation. -/
structure Mixed where
  space : Submodule ℝ S.H1
  closed : IsClosed (space : Set S.H1)
  zeroTrace : S.h10ToH1.toLinearMap.range ≤ space

def trials (W : Mixed Ω) (k : SpectralIndex) : Set ℝ :=
  {r | ∃ L : AdmissibleVariationalSubspace (neumannVariationalProblem Ω) k,
    L.carrier ≤ W.space ∧ r = variationalSubspaceSup _ _ L}

def mixed (W : Mixed Ω) (k : SpectralIndex) := sInf (trials Ω W k)

theorem trials_lower (W : Mixed Ω) (k : SpectralIndex) :
    ∀ r ∈ trials Ω W k, neumann Ω k ≤ r := by
  rintro _ ⟨L,_,rfl⟩
  exact csInf_le (Neumann.valid Ω k).bddBelow ⟨L,rfl⟩

private theorem transfer (W : Mixed Ω) (k : SpectralIndex)
    (L : AdmissibleVariationalSubspace (dirichletVariationalProblem Ω) k) :
    ∃ r ∈ trials Ω W k, r ≤ variationalSubspaceSup _ _ L := by
  let f := S.h10ToH1.toLinearMap.comp L.carrier.subtype
  have hf : Function.Injective f := S.h10ToH1.injective.comp L.carrier.subtype_injective
  let e := LinearEquiv.ofInjective f hf
  let U : AdmissibleVariationalSubspace (neumannVariationalProblem Ω) k :=
    ⟨f.range, L.basis.map e, fun u hu =>
      (map_ne_zero_iff _ S.toL2_injective).mpr (fun he => hu (Subtype.ext he))⟩
  have hi : U.carrier ≤ W.space := by
    rintro _ ⟨x,rfl⟩
    exact W.zeroTrace ⟨x.val, rfl⟩
  refine ⟨_, ⟨U,hi,rfl⟩, csSup_le U.rayleigh_nonempty ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  have hy : y ≠ 0 := by intro h; apply hx; rw [h,map_zero]
  apply le_csSup L.rayleigh_bddAbove
  refine ⟨y,hy,?_⟩
  change S.gradH1 (S.h10ToH1 y) (S.h10ToH1 y) / ‖S.toL2 (S.h10ToH1 y)‖^2 =
    S.gradH10 y y / ‖S.toL2H10 y‖^2
  rw [S.gradH1_spec, S.gradH10_spec, S.toL2H10_spec]

theorem bracketing (W : Mixed Ω) (k : SpectralIndex) :
    neumann Ω k ≤ mixed Ω W k ∧ mixed Ω W k ≤ variationalEigenvalueAt
      (dirichletVariationalProblem Ω) ⟨k,Dirichlet.valid Ω k⟩ := by
  have h := Dirichlet.valid Ω k
  obtain ⟨_, L,rfl⟩ := h.nonempty
  obtain ⟨r,hr,_⟩ := transfer Ω W k L
  refine ⟨le_csInf ⟨r,hr⟩ (trials_lower Ω W k), le_csInf h.nonempty ?_⟩
  rintro _ ⟨U,rfl⟩
  obtain ⟨s,hs,he⟩ := transfer Ω W k U
  exact (csInf_le ⟨_,trials_lower Ω W k⟩ hs).trans he

theorem mixed_antitone {U W : Mixed Ω} (h : U.space ≤ W.space) (k : SpectralIndex) :
    mixed Ω W k ≤ mixed Ω U k := by
  obtain ⟨_,L,rfl⟩ := (Dirichlet.valid Ω k).nonempty
  obtain ⟨r,hr,_⟩ := transfer Ω U k L
  apply le_csInf ⟨r,hr⟩
  rintro _ ⟨V,hV,rfl⟩
  exact csInf_le ⟨_,trials_lower Ω W k⟩ ⟨V,hV.trans h,rfl⟩

variable [B : BoundaryTraceRealization Ω]

def ofObservation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : EuclideanBoundaryL2 Ω →L[ℝ] Y) : Mixed Ω where
  space := (C.comp B.trace).ker
  closed := (C.comp B.trace).isClosed_ker
  zeroTrace := by
    rw [← B.trace_kernel_eq_h10]
    intro u hu
    change C (B.trace u) = 0
    rw [show B.trace u = 0 from hu, map_zero]

def robin (α : ℝ) (ha : 0 ≤ α ∨ IsCompactOperator B.trace) (k : SpectralIndex) :=
  variationalEigenvalueAt (robinVariationalProblem Ω α) ⟨k,Robin.valid Ω α ha k⟩

theorem robin_mono {α β : ℝ} (ha : 0 ≤ α ∨ IsCompactOperator B.trace)
    (hb : 0 ≤ β ∨ IsCompactOperator B.trace) (hle : α ≤ β) (k : SpectralIndex) :
    robin Ω α ha k ≤ robin Ω β hb k := by
  apply le_csInf (Robin.valid Ω β hb k).nonempty
  rintro _ ⟨L,rfl⟩
  let U : AdmissibleVariationalSubspace (robinVariationalProblem Ω α) k :=
    ⟨L.carrier,L.basis,L.gamma_ne_zero⟩
  refine (csInf_le (Robin.valid Ω α ha k).bddBelow ⟨U,rfl⟩).trans
    (csSup_le U.rayleigh_nonempty ?_)
  rintro _ ⟨x,hx,rfl⟩
  refine le_trans ?_ (le_csSup L.rayleigh_bddAbove ⟨x,hx,rfl⟩)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [robinVariationalProblem, Robin.physicalForm, add_apply, smul_apply,
    smul_eq_mul, B.boundaryMassH1_spec, real_inner_self_eq_norm_sq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

theorem robin_attained [HasCompactTrace Ω] [HasRellichCompactEmbedding Ω]
    (α : ℝ) (ha : 0 ≤ α ∨ IsCompactOperator B.trace) (k : SpectralIndex) :
    ∃ u, IsRobinEigenpair Ω α (robin Ω α ha k) u := by
  obtain ⟨r,he,u,hu⟩ := (Robin.spectralTheorem Ω α).some_at (Robin.valid Ω α ha k)
  rw [variationalEigenvalue, dif_pos (Robin.valid Ω α ha k)] at he
  exact ⟨u, by unfold robin; rw [Option.some.inj he]; exact hu⟩

theorem steklov_attained [HasCompactTrace Ω] [HasRellichCompactEmbedding Ω]
    [HasDirichletPoincare Ω] (k : SpectralIndex)
    (hk : IsValidVariationalIndex (steklovVariationalProblem Ω) k) :
    ∃ u, IsSteklovEigenpair Ω
      (variationalEigenvalueAt (steklovVariationalProblem Ω) ⟨k,hk⟩) u := by
  obtain ⟨r,he,u,hu⟩ := (Steklov.spectralTheorem Ω).some_at hk
  rw [variationalEigenvalue,dif_pos hk] at he
  exact ⟨u, (Option.some.inj he).symm ▸ hu⟩

end ShapeAnalysis.Boundary
