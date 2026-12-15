import ShapeAnalysis.Spectrum.Cluster
import ShapeAnalysis.Spectrum.ModeCount

/-! Spectral inclusion from paired shifted residuals on the full form domain. -/
open SpectralGeometry Set
noncomputable section
namespace ShapeAnalysis.Cluster
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
private theorem paired_nonneg {a b : ℝ} (hab : a ≤ b) (g u v : W)
    (ho : inner ℝ u v = 0) (hu : inner ℝ g u ≤ a * ‖u‖^2)
    (hv : b * ‖v‖^2 ≤ inner ℝ g v) :
    0 ≤ inner ℝ (g - a • (u+v)) (g - b • (u+v)) := by
  have he := real_inner_self_nonneg (x := g - a • u - b • v)
  rw [← real_inner_self_eq_norm_sq] at hu hv
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm g u, real_inner_comm g v,
    real_inner_comm u v, ho] at he ⊢
  linear_combination he + mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hab) +
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hab)

variable (P : CompactVariationalEigenproblem V W)

/-- Mass image of the spectral space strictly below b. -/
def below (b : ℝ) := (P.spectralBand (Iio b)).map P.γ.toLinearMap

theorem outside {b : ℝ} {v : V} (ho : P.γ v ∈ (below P b)ᗮ) :
    b * ‖P.γ v‖^2 ≤ P.a v v := by
  have h (t) (ht : t < b) : t * ‖P.γ v‖^2 ≤ P.a v v := by
    have hm : P.massBand t ≤ below P b :=
      Submodule.map_mono (P.band_mono (Iic_subset_Iio.mpr ht))
    obtain ⟨c,hc,hgap⟩ := P.complement_gap t
    exact (mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)).trans
      (hgap v (Submodule.orthogonal_le hm ho))
  rcases (sq_nonneg ‖P.γ v‖).eq_or_lt with hz|hz
  · simpa only [← hz,mul_zero] using h (b-1) (by linarith)
  rw [← le_div_iff₀ hz]
  exact le_of_forall_lt_imp_le_of_dense fun t ht => (le_div_iff₀ hz).mpr (h t ht)

private theorem nonneg_of_split {a b : ℝ} (hab : a < b) {x u : V} {g : W}
    (hx : ∀ y, P.a x y = inner ℝ g (P.γ y))
    (hu : u ∈ P.spectralBand (Iic a)) (ho : P.γ (x-u) ∈ (below P b)ᗮ) :
    0 ≤ inner ℝ (g - a • P.γ x) (g - b • P.γ x) := by
  have hm : P.massBand a ≤ below P b :=
    Submodule.map_mono (P.band_mono (Iic_subset_Iio.mpr hab))
  have hh := Submodule.orthogonal_le hm ho
  have hz := orthogonal P hu hh
  have hm' := (Submodule.mem_orthogonal _ _).mp hh (P.γ u) ⟨u,hu,rfl⟩
  have hl : inner ℝ g (P.γ u) ≤ a * ‖P.γ u‖^2 := by
    rw [← hx,P.a_symmetric x u]
    rw [map_sub,sub_eq_zero] at hz
    rw [hz]
    exact P.band_bound (s := Iic a) (fun _ h => h) hu
  have hr : b * ‖P.γ (x-u)‖^2 ≤ inner ℝ g (P.γ (x-u)) := by
    refine (outside P ho).trans_eq ?_
    rw [map_sub P.a,sub_apply,hz,sub_zero,hx]
  have h := paired_nonneg hab.le g _ _ hm' hl hr
  rwa [map_sub,add_sub_cancel] at h

/-- No nonzero trial can have all of its mass outside the open window. -/
theorem count_of_exclusion {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (X : E →ₗ[ℝ] V)
    (hn : ∀ c, c ≠ 0 → ∀ u ∈ P.spectralBand (Iic a), P.γ (X c - u) ∉ (below P b)ᗮ) :
    P.countLE a + Module.finrank ℝ E ≤ P.countLT b := by
  let U := P.spectralBand (Iic a)
  let B := P.spectralBand (Iio b)
  let M := below P b
  let _ := P.band_finite (s := Iic a) (r := a) fun _ h => h
  let _ := P.band_finite (s := Iio b) (r := b) fun _ h => le_of_lt h
  let _ : FiniteDimensional ℝ M := Module.Finite.map B P.γ.toLinearMap
  let F : U × E →ₗ[ℝ] M := M.orthogonalProjectionOnto.toLinearMap.comp
    (P.γ.toLinearMap.comp ((X.comp (LinearMap.snd ℝ U E)) -
      (U.subtype.comp (LinearMap.fst ℝ U E))))
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨u,c⟩ h
    have ho : P.γ (X c - u.val) ∈ Mᗮ :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h
    have hc : c = 0 := by
      by_contra hc
      exact hn c hc u.val u.property ho
    subst c
    rw [map_zero,zero_sub,map_neg,neg_mem_iff] at ho
    have hu : P.γ u.val ∈ M := ⟨u.val,P.band_mono (Iic_subset_Iio.mpr hab) u.property,rfl⟩
    have hz := (Submodule.disjoint_def.mp M.orthogonal_disjoint) _ hu ho
    have he : u.val = 0 := by
      by_contra he
      exact P.band_mass_ne (s := Iic a) (r := a) (fun _ h => h) u.property he hz
    exact Prod.ext (Subtype.ext he) rfl
  have h := (LinearMap.finrank_le_finrank_of_injective hi).trans
    (Submodule.finrank_map_le P.γ.toLinearMap B)
  rw [Module.finrank_prod] at h
  exact h

/-- Each independent negative direction of the paired residual accounts for
one level in the open interval. Both endpoint eigenspaces are excluded. -/
theorem subspace_count {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (X : E →ₗ[ℝ] V) (G : E → W)
    (hx : ∀ c y, P.a (X c) y = inner ℝ (G c) (P.γ y))
    (hn : ∀ c, c ≠ 0 → inner ℝ (G c - a • P.γ (X c)) (G c - b • P.γ (X c)) < 0) :
    P.countLE a + Module.finrank ℝ E ≤ P.countLT b := by
  exact count_of_exclusion P hab X fun c hc _ hu ho =>
    (hn c hc).not_ge (nonneg_of_split P hab (hx c) hu ho)

/-- Strict negativity excludes both endpoints, including a multiple level. -/
theorem open_interval {a b : ℝ} (hab : a < b) {x : V} {g : W}
    (hx : ∀ y, P.a x y = inner ℝ g (P.γ y))
    (h : inner ℝ (g - a • P.γ x) (g - b • P.γ x) < 0) :
    P.countLE a < P.countLT b := by
  have he := subspace_count P hab (LinearMap.toSpanSingleton ℝ V x) (fun t : ℝ => t • g)
  rw [Module.finrank_self] at he
  apply he
  · intro c y
    simp only [LinearMap.toSpanSingleton_apply,map_smul,smul_apply,smul_eq_mul,hx,
      real_inner_smul_left]
  · intro c hc
    simp only [LinearMap.toSpanSingleton_apply,map_smul,smul_comm a c,smul_comm b c,
      ← smul_sub,real_inner_smul_left,real_inner_smul_right]
    rw [← mul_assoc,← sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) h

theorem count_increase {a b : ℝ} (hab : a ≤ b) {x : V} {g : W}
    (hx : ∀ y, P.a x y = inner ℝ g (P.γ y))
    (h : inner ℝ (g - a • P.γ x) (g - b • P.γ x) < 0) :
    P.countLE a < P.countLE b := by
  rcases hab.eq_or_lt with rfl|hab
  · exact (h.not_ge real_inner_self_nonneg).elim
  let _ := P.band_finite (s := Iic b) (r := b) fun _ h => h
  exact (open_interval P hab hx h).trans_le
    (Submodule.finrank_mono (P.band_mono Iio_subset_Iic_self))

end ShapeAnalysis.Cluster

namespace ShapeAnalysis.SpecGeo
open Sobolev
variable {d : ℕ} (Ω : EuclideanDomain d)

/-- Two tests isolate the (k+1)-st level. The lower neighbor is absent
at the ground state. Neither a normalization nor an orthogonality
condition on the trial function is required. -/
theorem temple {k : ℕ} {a b l u : ℝ}
    (hp : ∀ hk : 0 < k, level Ω ⟨k,hk⟩ ≤ a)
    (hn : b ≤ level Ω ⟨k+2,by omega⟩) (hl : l < b) (hu : a < u)
    {x : zeroGraph Ω} {g : EuclideanL2 Ω}
    (hx : ∀ y, inner ℝ (gradZero Ω x) (gradZero Ω y) = inner ℝ g (valueZero Ω y))
    (h₁ : inner ℝ (g - l • valueZero Ω x) (g - b • valueZero Ω x) < 0)
    (h₂ : inner ℝ (g - a • valueZero Ω x) (g - u • valueZero Ω x) < 0) :
    level Ω ⟨k+1,by omega⟩ ∈ Ioo l u := by
  let P := compactProblem Ω
  have hprev : k ≤ P.countLE a := by
    rcases Nat.eq_zero_or_pos k with he|he
    · exact he ▸ Nat.zero_le _
    exact (P.level_le_iff ⟨⟨k,he⟩,valid Ω _⟩ a).mp (hp he)
  have hnext : ¬ k+2 ≤ P.countLT b :=
    fun h => hn.not_gt ((P.level_lt_iff ⟨⟨k+2,by omega⟩,valid Ω _⟩ b).mpr h)
  have hL := Cluster.open_interval P hl (x := x) (g := g) hx h₁
  have hU := Cluster.open_interval P hu (x := x) (g := g) hx h₂
  constructor
  · exact lt_of_not_ge fun h => hnext (Nat.succ_le_of_lt
      (lt_of_le_of_lt ((P.level_le_iff ⟨⟨k+1,by omega⟩,valid Ω _⟩ l).mp h) hL))
  · exact (P.level_lt_iff ⟨⟨k+1,by omega⟩,valid Ω _⟩ u).mpr (hprev.trans_lt hU)

end ShapeAnalysis.SpecGeo
