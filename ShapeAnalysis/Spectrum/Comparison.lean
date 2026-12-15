import ShapeAnalysis.Analysis.Pullback

/-! Comparison of all Dirichlet levels by transporting trial spaces. -/
noncomputable section
open Set SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo

variable {d : ℕ} (Ω : EuclideanDomain d) {k : SpectralIndex}

/-- An injective family of dimension k suffices for a min-max upper estimate. -/
theorem upper_of_injection {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] zeroGraph Ω) (hf : Function.Injective f)
    (hdim : Module.finrank ℝ E = k.val) {b : ℝ}
    (h : ∀ x, x ≠ 0 → variationalRayleighQuotient (problem Ω) (f x) ≤ b) :
    level Ω k ≤ b := by
  have hr : Module.finrank ℝ (LinearMap.range f) = k.val :=
    (LinearMap.finrank_range_of_inj hf).trans hdim
  let L : AdmissibleVariationalSubspace (problem Ω) k :=
    ⟨LinearMap.range f, Module.finBasisOfFinrankEq ℝ _ hr, fun u hu =>
      (map_ne_zero_iff _ (Pullback.value_injective Ω)).mpr (fun e => hu (Subtype.ext e))⟩
  apply upper_of_trial Ω L
  rintro ⟨_, x, rfl⟩ hx
  exact h x (fun e => hx (Subtype.ext (by exact e ▸ map_zero f)))

theorem attained (k : SpectralIndex) :
    ∃ L : AdmissibleVariationalSubspace (problem Ω) k,
      ∀ x : L.carrier, x ≠ 0 → variationalRayleighQuotient (problem Ω) x ≤ level Ω k := by
  let _ := realization Ω
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  obtain ⟨L,hL⟩ := (dirichletProblem Ω).minmax_attained ⟨k, valid Ω k⟩
  change variationalSubspaceSup (problem Ω) k L = level Ω k at hL
  refine ⟨L, fun x hx => ?_⟩
  rw [← hL]
  exact le_csSup L.rayleigh_bddAbove ⟨x, hx, rfl⟩

variable (D : EuclideanDomain d)

/-- An affine copy of the source fits inside D after pulling back by e. -/
theorem level_affine_le (e : Euc d ≃ᴬ[ℝ] Euc d)
    (hs : e ⁻¹' (Ω.carrier : Set (Euc d)) ⊆ D.carrier)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, ‖e.toAffineEquiv.linear v‖ ≤ c * ‖v‖)
    (k : SpectralIndex) : level D k ≤ c ^ 2 * level Ω k := by
  obtain ⟨T, ht, hT⟩ := Pullback.exists_transfer e hs hc h
  obtain ⟨L, hL⟩ := attained Ω k
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  refine upper_of_injection D (T.toLinearMap.comp L.carrier.subtype)
    (ht.comp L.carrier.subtype_injective) ?_ (fun x hx =>
      (hT x).trans (mul_le_mul_of_nonneg_left (hL x hx) (sq_nonneg c)))
  rw [Module.finrank_eq_card_basis L.basis, Fintype.card_fin]
  rfl

theorem level_antitone (hs : (Ω.carrier : Set (Euc d)) ⊆ D.carrier) (k : SpectralIndex) :
    level D k ≤ level Ω k := by
  simpa using level_affine_le Ω D (ContinuousAffineEquiv.refl ℝ _) hs
    (c := 1) zero_le_one (fun v => by rw [one_mul]; exact le_rfl) k

/-- The Jacobian cancels in the quotient. Multiplicities are retained. -/
theorem level_similarity (e : Euc d ≃ᴬ[ℝ] Euc d)
    (he : e '' (D.carrier : Set (Euc d)) = Ω.carrier)
    {c : ℝ} (hc : 0 < c) (h : ∀ v, ‖e.toAffineEquiv.linear v‖ = c * ‖v‖)
    (k : SpectralIndex) : level Ω k = level D k / c ^ 2 := by
  have h₁ : e ⁻¹' (Ω.carrier : Set (Euc d)) ⊆ D.carrier := by
    rw [← he, Set.preimage_image_eq _ e.injective]
  have h₂ : e.symm ⁻¹' (D.carrier : Set (Euc d)) ⊆ Ω.carrier := by
    rw [← he]
    exact fun x hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩
  have hinv (v) : ‖e.symm.toAffineEquiv.linear v‖ ≤ c⁻¹ * ‖v‖ := by
    have hv := h (e.toAffineEquiv.linear.symm v)
    rw [LinearEquiv.apply_symm_apply] at hv
    rw [hv, inv_mul_cancel_left₀ hc.ne']
    exact le_rfl
  apply le_antisymm
  · rw [div_eq_inv_mul, ← inv_pow]
    exact level_affine_le D Ω e.symm h₂ (inv_pos.mpr hc).le hinv k
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact level_affine_le Ω D e h₁ hc.le (fun v => (h v).le) k

end ShapeAnalysis.SpecGeo
