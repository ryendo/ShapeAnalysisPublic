import ShapeAnalysis.Variation.Affine

/-! From a mass projection bound to certified directional derivatives. -/
noncomputable section
open Set SpectralGeometry SpectralGeometry.Sobolev Submodule
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} {Ω : EuclideanDomain d} {k : SpectralIndex} {x u : zeroGraph Ω}
  {l U δ η : ℝ}

theorem orientedMode (Ω : EuclideanDomain d) (k : SpectralIndex) (x : zeroGraph Ω) :
    ∃ u, UnitMode Ω k u ∧ 0 ≤ inner ℝ (valueZero Ω u) (valueZero Ω x) := by
  obtain ⟨u,hu⟩ := unitMode_exists Ω k
  rcases le_total 0 (inner ℝ (valueZero Ω u) (valueZero Ω x)) with h|h
  · exact ⟨u,hu,h⟩
  · exact ⟨-u,⟨by simpa using hu.unit,fun v => by simp [hu.equation]⟩,by simpa using h⟩

private theorem correlation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Submodule ℝ H} [FiniteDimensional ℝ S] (hd : Module.finrank ℝ S = 1)
    {v w : H} (hv : v ∈ S) (hn : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hs : 0 ≤ inner ℝ v w) (he : ‖w - S.starProjection w‖ ≤ δ) :
    1 - inner ℝ v w ≤ δ^2 := by
  have hf : span ℝ {v} = S := Submodule.eq_of_le_of_finrank_le
    (span_le.mpr (singleton_subset_iff.mpr hv)) (by
      rw [hd,finrank_span_singleton (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))])
  have h := (show S ≤ span ℝ {v} from hf.ge) (S.starProjection_apply_mem w)
  obtain ⟨c,hc⟩ := mem_span_singleton.mp h
  have hp := (mem_orthogonal _ _).mp (sub_starProjection_mem_orthogonal w) v hv
  rw [← hc,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
    one_pow,mul_one,sub_eq_zero] at hp
  have hl := (le_abs_self _).trans (abs_real_inner_le_norm v w)
  rw [hn,hw,one_mul] at hl
  have hh := norm_sq_eq_add_norm_sq_starProjection w S
  rw [starProjection_orthogonal_val,← hc,norm_smul,Real.norm_eq_abs,hw,hn,mul_one,sq_abs] at hh
  rw [← hc] at he
  nlinarith only [hh,pow_le_pow_left₀ (norm_nonneg _) he 2,hp,
    mul_le_mul_of_nonneg_left hl hs]

/-- The projection bound controls the mass overlap after orienting the
true eigenfunction. The weak equation then controls the gradient error. -/
theorem UnitMode.gradient_error (hu : UnitMode Ω k u)
    (hd : Module.finrank ℝ (eigenspace Ω k) = 1)
    (hx : ‖valueZero Ω x‖ = 1)
    (hs : 0 ≤ inner ℝ (valueZero Ω u) (valueZero Ω x))
    (he : ‖valueZero Ω x - (eigenspace Ω k).starProjection (valueZero Ω x)‖ ≤ δ)
    (hl : l ≤ level Ω k) (hh : level Ω k ≤ U) (hr : ‖gradZero Ω x‖^2 ≤ U) :
    ‖gradZero Ω u - gradZero Ω x‖^2 ≤ U-l + 2*U*δ^2 := by
  have hc := correlation hd (v := valueZero Ω u) ⟨u,hu.equation,rfl⟩ hu.unit hx hs he
  have h := (mul_le_mul_of_nonneg_left hc (level_pos Ω k).le).trans
    (mul_le_mul_of_nonneg_right hh (sq_nonneg δ))
  rw [norm_sub_sq_real,hu.energy,hu.equation]
  linarith only [h,hl,hr]

theorem affineRate_difference (A : Euc d →L[ℝ] Euc d) (hA : ‖A‖ ≤ 1)
    (hu : ‖gradZero Ω u‖^2 ≤ U) (hx : ‖gradZero Ω x‖^2 ≤ U)
    (h : ‖gradZero Ω u - gradZero Ω x‖^2 ≤ U-l + 2*U*δ^2)
    (he : 0 ≤ η) (hb : 16*U*(U-l + 2*U*δ^2) ≤ η^2) :
    |affineRate u A - affineRate x A| ≤ η := by
  let g := gradZero Ω u
  let v := gradZero Ω x
  let B := Pullback.action Ω A
  have h₀ : 0 ≤ U := le_trans (sq_nonneg _) hu
  have hc (w) : ‖B w‖ ≤ ‖w‖ :=
    (B.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((Pullback.action_bound Ω A).trans hA))
  have h₁ := (abs_real_inner_le_norm (B (g-v)) g).trans
    (mul_le_mul (hc (g-v)) (Real.le_sqrt_of_sq_le hu) (norm_nonneg _) (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm (B v) (g-v)).trans
    (mul_le_mul_of_nonneg_right ((hc v).trans (Real.le_sqrt_of_sq_le hx)) (norm_nonneg _))
  have h₃ : |affineRate u A - affineRate x A| ≤ 4 * Real.sqrt U * ‖g-v‖ := by
    change |-(2*inner ℝ (B g) g) - -(2*inner ℝ (B v) v)| ≤ _
    rw [map_sub,inner_sub_left] at h₁
    rw [inner_sub_right] at h₂
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  refine h₃.trans (le_of_sq_le_sq ?_ he)
  rw [mul_pow,mul_pow,Real.sq_sqrt h₀]
  norm_num
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hb

/-- The trial need not be normalized. The same error radius works for
every velocity gradient in the operator unit ball. -/
theorem rate_error (hd : Module.finrank ℝ (eigenspace Ω k) = 1)
    (hx : valueZero Ω x ≠ 0)
    (hp : ‖(span ℝ {valueZero Ω x}).starProjection -
      (eigenspace Ω k).starProjection‖ ≤ δ)
    (hl : l ≤ level Ω k) (hh : level Ω k ≤ U)
    (hr : ‖gradZero Ω x‖^2 ≤ U * ‖valueZero Ω x‖^2)
    (he : 0 ≤ η) (hb : 16*U*(U-l + 2*U*δ^2) ≤ η^2) :
    ∃ u, UnitMode Ω k u ∧ ∀ A : Euc d →L[ℝ] Euc d, ‖A‖ ≤ 1 →
      |affineRate u A - affineRate x A / ‖valueZero Ω x‖^2| ≤ η := by
  let t := ‖valueZero Ω x‖⁻¹
  let y := t • x
  have hn := norm_ne_zero_iff.mpr hx
  have h₀ : 0 ≤ t := by unfold t; positivity
  have hy : ‖valueZero Ω y‖ = 1 := by
    rw [show y = t • x from rfl, map_smul,norm_smul,Real.norm_of_nonneg h₀]
    exact inv_mul_cancel₀ hn
  have hv : ‖gradZero Ω y‖^2 ≤ U := by
    change ‖gradZero Ω (t • x)‖^2 ≤ _
    rw [map_smul,norm_smul,Real.norm_of_nonneg h₀,mul_pow]
    exact (mul_le_mul_of_nonneg_left hr (sq_nonneg t)).trans_eq (by
      unfold t
      field_simp)
  let S := span ℝ {valueZero Ω x}
  have hm : valueZero Ω y ∈ S := by
    change valueZero Ω (t • x) ∈ _
    rw [map_smul]
    exact S.smul_mem t (subset_span (mem_singleton _))
  have hg := ((S.starProjection - (eigenspace Ω k).starProjection).le_opNorm
    (valueZero Ω y)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  rw [hy,mul_one,sub_apply,starProjection_eq_self_iff.mpr hm] at hg
  obtain ⟨u,hu,hs⟩ := orientedMode Ω k y
  have hw := hu.gradient_error hd hy hs hg hl hh hv
  refine ⟨u,hu,fun A hA => ?_⟩
  have eq : affineRate y A = affineRate x A / ‖valueZero Ω x‖^2 := by
    simp only [affineRate,y,t,map_smul,real_inner_smul_left,real_inner_smul_right]
    field_simp
  rw [← eq]
  exact affineRate_difference A hA (hu.energy.le.trans hh) hv hw he hb

end ShapeAnalysis.SpecGeo
