import ShapeAnalysis.Spectrum.Cluster
import ShapeAnalysis.Spectrum.ModeCount
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Symmetric spectral subspace errors in the operator norm of orthogonal projections. -/
noncomputable section
open SpectralGeometry Set Submodule
namespace ShapeAnalysis.Cluster

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {A B : Submodule ℝ W} [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {δ : ℝ}

private theorem nearest (B : Submodule ℝ W) [FiniteDimensional ℝ B] {x y : W}
    (hy : y ∈ B) : ‖Bᗮ.starProjection x‖ ≤ ‖x - y‖ := by
  have h := Bᗮ.norm_starProjection_apply_le (x-y)
  rw [map_sub, starProjection_orthogonal_val y, starProjection_eq_self_iff.mpr hy,
    sub_self, sub_zero] at h
  exact h

/-- Projecting onto a space of equal dimension preserves the same error
bound in the reverse direction. -/
theorem reverse_gap (hdim : Module.finrank ℝ A = Module.finrank ℝ B) (hd : 0 ≤ δ)
    (hf : ∀ x ∈ A, ‖Bᗮ.starProjection x‖ ≤ δ * ‖x‖) :
    ∀ y ∈ B, ‖Aᗮ.starProjection y‖ ≤ δ * ‖y‖ := by
  intro y hy
  by_cases hδ : 1 ≤ δ
  · exact (Aᗮ.norm_starProjection_apply_le y).trans (le_mul_of_one_le_left (norm_nonneg _) hδ)
  have hs : 0 < 1 - δ^2 := by nlinarith
  let f := B.orthogonalProjectionOnto.toLinearMap.comp A.subtype
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x h
    have hz : B.starProjection x.val = 0 := congrArg Subtype.val h
    have hl := hf x.val x.property
    rw [starProjection_orthogonal_val, hz, sub_zero] at hl
    exact Subtype.ext (norm_le_zero_iff.mp (by nlinarith [norm_nonneg x.val]))
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hdim).mp hi ⟨y,hy⟩
  have hp : B.starProjection x.val = y := congrArg Subtype.val hx
  have h₁ := norm_sq_eq_add_norm_sq_starProjection x.val B
  have h₂ := starProjection_inner_eq_zero x.val y hy
  rw [hp] at h₁ h₂
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm] at h₂
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) (hf x.val x.property) 2
  have h₄ : (1-δ^2)*‖x.val‖^2 ≤ ‖y‖^2 := by nlinarith
  refine (nearest A (A.smul_mem (1-δ^2) x.property)).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le]
  linear_combination (1-δ^2) * h₄ + 2*(δ^2-1)*h₂

private theorem complement_gap (hd : 0 ≤ δ)
    (hf : ∀ x ∈ A, ‖Bᗮ.starProjection x‖ ≤ δ * ‖x‖) {v : W} (hv : v ∈ Bᗮ) :
    ‖A.starProjection v‖ ≤ δ * ‖v‖ := by
  let x := A.starProjection v
  by_cases hz : x = 0
  · change ‖x‖ ≤ _
    rw [hz,norm_zero]
    exact mul_nonneg hd (norm_nonneg _)
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hz
  have hx : x ∈ A := A.starProjection_apply_mem v
  have ho := (mem_orthogonal' _ _).mp hv _ (B.starProjection_apply_mem x)
  have he : inner ℝ v (Bᗮ.starProjection x) = ‖x‖^2 := by
    have h := starProjection_inner_eq_zero v x hx
    rw [inner_sub_left, sub_eq_zero] at h
    rw [starProjection_orthogonal_val, inner_sub_right, ho, sub_zero, h]
    exact real_inner_self_eq_norm_sq _
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm v (Bᗮ.starProjection x))
  rw [he] at hu
  apply le_of_mul_le_mul_right _ ht
  exact le_trans (by rw [← sq]; exact hu) ((mul_le_mul_of_nonneg_left (hf x hx)
    (norm_nonneg v)).trans_eq (by ring))

/-- A one-sided relative bound controls the operator norm of the difference
of the projections, with no extra factor. -/
theorem projection_gap (hdim : Module.finrank ℝ A = Module.finrank ℝ B) (hd : 0 ≤ δ)
    (hf : ∀ x ∈ A, ‖Bᗮ.starProjection x‖ ≤ δ * ‖x‖) :
    ‖A.starProjection - B.starProjection‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro v
  let u := A.starProjection (Bᗮ.starProjection v)
  let w := Aᗮ.starProjection (B.starProjection v)
  have hu : u ∈ A := A.starProjection_apply_mem _
  have hw : w ∈ Aᗮ := Aᗮ.starProjection_apply_mem _
  have he : (A.starProjection - B.starProjection) v = u - w := by
    simp only [u,w,sub_apply,starProjection_orthogonal_val,map_sub]
    abel
  have h₁ : ‖u‖ ≤ δ * ‖Bᗮ.starProjection v‖ :=
    complement_gap hd hf (Bᗮ.starProjection_apply_mem _)
  have h₂ : ‖w‖ ≤ δ * ‖B.starProjection v‖ :=
    reverse_gap hdim hd hf _ (B.starProjection_apply_mem v)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he,norm_sub_sq_real,(mem_orthogonal _ _).mp hw u hu, mul_zero,sub_zero,
    mul_pow,norm_sq_eq_add_norm_sq_starProjection v B,mul_add,add_comm]
  exact add_le_add (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h₂ _)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h₁ _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [CompleteSpace W] (P : CompactVariationalEigenproblem V W)

instance window_finite (a b : ℝ) : FiniteDimensional ℝ (window P a b) := by
  let _ := P.massBand_finite b
  exact finiteDimensional_of_le (show window P a b ≤ P.massBand b from inf_le_left)

theorem mass_dimension (r : ℝ) : Module.finrank ℝ (P.massBand r) = P.countLE r := by
  let E := P.spectralBand (Iic r)
  let f := P.γ.toLinearMap.comp E.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply Subtype.ext
    by_contra hn
    exact P.band_mass_ne (r := r) (fun _ h => h) x.property hn hx
  have h := LinearMap.finrank_range_of_inj hf
  rw [show LinearMap.range f = P.massBand r by
    rw [show f = P.γ.toLinearMap.comp E.subtype from rfl, LinearMap.range_comp,
      E.range_subtype]; rfl] at h
  exact h

/-- The window includes the upper endpoint with its entire multiplicity. -/
theorem window_dimension {a b : ℝ} (hab : a ≤ b) :
    P.countLE a + Module.finrank ℝ (window P a b) = P.countLE b := by
  let _ := P.massBand_finite b
  rw [← mass_dimension,← mass_dimension P b,window,inf_comm]
  exact finrank_add_inf_finrank_orthogonal
    (Submodule.map_mono (P.band_mono (Iic_subset_Iic.mpr hab)))

/-- An error bound for the entire spectral projection in mass space.
The trial dimension is counted after applying the mass embedding. -/
theorem spectral_projection_error {a b ρ ε : ℝ} (ha : a < ρ) (hb : ρ < b) (he : 0 ≤ ε)
    (U : Submodule ℝ V) [FiniteDimensional ℝ U]
    (hdim : P.countLE a + Module.finrank ℝ (U.map P.γ.toLinearMap) = P.countLE b)
    (hr : ∀ x ∈ U, ‖P.γ x‖ = 1 → ∀ y,
      |P.a x y - ρ * inner ℝ (P.γ x) (P.γ y)| ≤ ε * ‖P.γ y‖) :
    ‖(U.map P.γ.toLinearMap).starProjection - (window P a b).starProjection‖ ≤
      ε / min (ρ-a) (b-ρ) := by
  have hd := Nat.add_left_cancel (hdim.trans (window_dimension P (ha.trans hb).le).symm)
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  apply projection_gap hd (by positivity)
  rintro _ ⟨x,hx,rfl⟩
  change ‖(window P a b)ᗮ.starProjection (P.γ x)‖ ≤ _ * ‖P.γ x‖
  by_cases h : P.γ x = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have hn : ‖P.γ (‖P.γ x‖⁻¹ • x)‖ = 1 := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  obtain ⟨z,hz,hu⟩ := sharp_residual P ha hb he _ (hr _ (U.smul_mem _ hx) hn)
  have hproj := (nearest _ hz).trans hu
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hp,mul_comm ‖P.γ x‖] at hproj
  exact hproj

/-- A single nonzero trial suffices for a one-dimensional spectral window.
The bound is invariant under sign changes of the trial. -/
theorem line_projection_error {a b ρ : ℝ} (ha : a < ρ) (hb : ρ < b) (hd : 0 ≤ δ)
    (hdim : Module.finrank ℝ (window P a b) = 1) {x : V} {g : W}
    (hx : P.γ x ≠ 0) (he : ∀ y, P.a x y = inner ℝ g (P.γ y))
    (hr : ‖g - ρ • P.γ x‖ ≤ δ * min (ρ-a) (b-ρ) * ‖P.γ x‖) :
    ‖(span ℝ {P.γ x}).starProjection - (window P a b).starProjection‖ ≤ δ := by
  have hp := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  obtain ⟨z,hz,h⟩ := sharp_residual P ha hb (norm_nonneg (g - ρ • P.γ x)) x (by
    intro y
    rw [he,← real_inner_smul_left,← inner_sub_left]
    exact abs_real_inner_le_norm _ _)
  have hl := (nearest _ hz).trans (h.trans ((div_le_iff₀ hp).mpr
    (by rw [mul_right_comm]; exact hr : ‖g - ρ • P.γ x‖ ≤ δ * ‖P.γ x‖ * min (ρ-a) (b-ρ))))
  apply projection_gap ((finrank_span_singleton hx).trans hdim.symm) hd
  intro v hv
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
  rw [map_smul,norm_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

end ShapeAnalysis.Cluster

namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} (Ω : EuclideanDomain d)

/-- The lower boundary of a window can coincide with the preceding level. -/
theorem simple_window (k : ℕ) {a b : ℝ}
    (hp : ∀ h : 0 < k, level Ω ⟨k,h⟩ ≤ a)
    (hk : level Ω ⟨k+1,by omega⟩ ∈ Ioc a b)
    (hn : b < level Ω ⟨k+2,by omega⟩) :
    Module.finrank ℝ (Cluster.window (compactProblem Ω) a b) = 1 := by
  let P := compactProblem Ω
  have hlo : k ≤ P.countLE a := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact Nat.zero_le _
    · exact (P.level_le_iff ⟨⟨k,h⟩,valid Ω _⟩ a).mp (hp h)
  have hhi : ¬ k+1 ≤ P.countLE a :=
    fun h => hk.1.not_ge ((P.level_le_iff ⟨⟨k+1,by omega⟩,valid Ω _⟩ a).mpr h)
  have hl : k+1 ≤ P.countLE b :=
    (P.level_le_iff ⟨⟨k+1,by omega⟩,valid Ω _⟩ b).mp hk.2
  have hu : ¬ k+2 ≤ P.countLE b :=
    fun h => hn.not_ge ((P.level_le_iff ⟨⟨k+2,by omega⟩,valid Ω _⟩ b).mpr h)
  have hd := Cluster.window_dimension P (hk.1.le.trans hk.2)
  change Module.finrank ℝ (Cluster.window P a b) = 1
  omega

/-- The mass image of all weak solutions at a numbered Dirichlet level. -/
def eigenspace (k : SpectralIndex) :=
  variationalEigenspace (problem Ω) (level Ω k)

instance eigenspace_finite (k : SpectralIndex) : FiniteDimensional ℝ (eigenspace Ω k) :=
  (compactProblem Ω).mass_finite _

theorem eigenspace_le_window (k : SpectralIndex) {a b : ℝ} (hk : level Ω k ∈ Ioc a b) :
    eigenspace Ω k ≤ Cluster.window (compactProblem Ω) a b := by
  let P := compactProblem Ω
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨x, P.solution_le_band (show level Ω k ∈ Iic b from hk.2) hx, rfl⟩,
    (mem_orthogonal _ _).mpr ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  let L := (innerₗ _ (P.γ x)).comp P.γ.toLinearMap
  have h : P.spectralBand (Iic a) ≤ LinearMap.ker L := by
    refine iSup_le fun t z hz => ?_
    exact P.mass_orthogonal (ne_of_gt (lt_of_le_of_lt t.property hk.1)) hx hz
  rw [real_inner_comm]
  exact h hy

theorem eigenspace_eq_window (k : SpectralIndex) {a b : ℝ} (hk : level Ω k ∈ Ioc a b)
    (hd : Module.finrank ℝ (Cluster.window (compactProblem Ω) a b) = 1) :
    eigenspace Ω k = Cluster.window (compactProblem Ω) a b := by
  have hn : eigenspace Ω k ≠ ⊥ :=
    (isVariationalEigenvalue_iff_eigenspace_ne_bot _ _).mp
      ((compactProblem Ω).spectralTheorem.realized ⟨k,valid Ω k⟩)
  apply Submodule.eq_of_le_of_finrank_le (eigenspace_le_window Ω k hk)
  rw [hd]
  exact (Module.finrank_pos_iff (R := ℝ)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)

end ShapeAnalysis.SpecGeo
