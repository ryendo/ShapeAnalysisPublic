import ShapeAnalysis.Spectrum.SpecGeo

/-! A posteriori mass-space errors for an arbitrary isolated spectral window. -/
open SpectralGeometry Set
noncomputable section
namespace ShapeAnalysis.Cluster
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (P : CompactVariationalEigenproblem V W)

def window (a b : ℝ) := P.massBand b ⊓ (P.massBand a)ᗮ

theorem orthogonal {r : ℝ} {x y : V} (hx : x ∈ P.spectralBand (Iic r))
    (hy : P.γ y ∈ (P.massBand r)ᗮ) : P.a x y = 0 := by
  classical
  obtain ⟨f,hf,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun t : Iic r => variationalSolutionSpace P.toVariationalEigenproblem t.val) x).mp hx
  simp only [Finsupp.sum, map_sum, sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have he : P.a (f i) y = i.val * inner ℝ (P.γ (f i)) (P.γ y) := hf i y
  rw [he]
  exact mul_eq_zero_of_right _ ((Submodule.mem_orthogonal _ _).mp hy (P.γ (f i))
    ⟨f i,P.solution_le_band i.property (hf i),rfl⟩)

theorem split (r : ℝ) (x : V) :
    ∃ u ∈ P.spectralBand (Iic r), P.γ (x-u) ∈ (P.massBand r)ᗮ := by
  let _ := P.massBand_finite r
  obtain ⟨u,hu,he⟩ := (P.massBand r).starProjection_apply_mem (P.γ x)
  refine ⟨u,hu,?_⟩
  rw [map_sub, show P.γ u = _ from he]
  exact (P.massBand r).sub_starProjection_mem_orthogonal _

private theorem cancel {g e t : ℝ} (hg : 0 < g) (he : 0 ≤ e) (ht : 0 ≤ t)
    (h : g * t^2 ≤ e * t) : t ≤ e/g := by
  rcases ht.eq_or_lt with h0|h0
  · rw [← h0]; exact div_nonneg he hg.le
  rw [le_div_iff₀ hg]
  apply le_of_mul_le_mul_right _ h0
  linarith

/-- A residual tested on the full form domain controls leakage on both
sides of the cluster. No simple eigenvalue or choice of sign is required. -/
theorem sharp_residual {a b ρ ε : ℝ} (ha : a < ρ) (hb : ρ < b) (he : 0 ≤ ε)
    (x : V) (hr : ∀ y, |P.a x y - ρ * inner ℝ (P.γ x) (P.γ y)| ≤ ε * ‖P.γ y‖) :
    ∃ z ∈ window P a b, ‖P.γ x - z‖ ≤ ε / min (ρ-a) (b-ρ) := by
  obtain ⟨u,hu,hlo⟩ := split P a x
  obtain ⟨v,hv,hhi⟩ := split P b x
  have hin : P.massBand a ≤ P.massBand b :=
    Submodule.map_mono (P.band_mono (Iic_subset_Iic.mpr (ha.trans hb).le))
  have hU : P.γ u ∈ P.massBand a := ⟨u,hu,rfl⟩
  have hV : P.γ v ∈ P.massBand b := ⟨v,hv,rfl⟩
  have hl : (ρ-a) * ‖P.γ u‖^2 ≤ ρ * inner ℝ (P.γ x) (P.γ u) - P.a x u := by
    have he₁ := orthogonal P hu hlo
    have he₂ := (Submodule.mem_orthogonal _ _).mp hlo _ hU
    rw [map_sub, sub_eq_zero, P.a_symmetric u x] at he₁
    rw [map_sub, inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq, real_inner_comm] at he₂
    rw [he₁,he₂]
    linarith [P.band_bound (s := Iic a) (r := a) (fun _ h => h) hu]
  have hh : (b-ρ) * ‖P.γ (x-v)‖^2 ≤
      P.a x (x-v) - ρ * inner ℝ (P.γ x) (P.γ (x-v)) := by
    have he₁ := orthogonal P hv hhi
    have he₂ := (Submodule.mem_orthogonal _ _).mp hhi _ hV
    have e : P.a (x-v) (x-v) = P.a x (x-v) := by
      rw [map_sub P.a, sub_apply, he₁, sub_zero]
    have f : ‖P.γ (x-v)‖^2 = inner ℝ (P.γ x) (P.γ (x-v)) := by
      rw [← real_inner_self_eq_norm_sq]
      exact (show inner ℝ (P.γ (x-v)) (P.γ (x-v)) = _ by
        conv_lhs => lhs; rw [map_sub]
        rw [inner_sub_left, he₂, sub_zero])
    obtain ⟨c,hc,hgap⟩ := P.complement_gap b
    have ht := (mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)).trans (hgap (x-v) hhi)
    rw [e] at ht
    rw [← f]
    linarith
  have ho := (Submodule.mem_orthogonal _ _).mp hhi _ (hin hU)
  have hnorm : ‖P.γ (x-v-u)‖^2 = ‖P.γ u‖^2 + ‖P.γ (x-v)‖^2 := by
    rw [map_sub,norm_sub_sq_real,real_inner_comm,ho]
    ring
  have htest : min (ρ-a) (b-ρ) * ‖P.γ (x-v-u)‖^2 ≤ ε * ‖P.γ (x-v-u)‖ := by
    have h := (abs_le.mp (hr (x-v-u))).2
    rw [map_sub (P.a x),map_sub P.γ,inner_sub_right] at h
    rw [hnorm,mul_add,map_sub P.γ (x-v) u]
    refine le_trans (add_le_add (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sq_nonneg _)) hl) (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (sq_nonneg _)) hh)) ?_
    linarith
  refine ⟨P.γ v - P.γ u, ⟨(P.massBand b).sub_mem hV (hin hU),?_⟩,?_⟩
  · have ht : P.γ (x-v) ∈ (P.massBand a)ᗮ := Submodule.orthogonal_le hin hhi
    have hz := (P.massBand a)ᗮ.sub_mem hlo ht
    rw [map_sub,map_sub,sub_sub_sub_cancel_left] at hz
    exact hz
  · rw [show P.γ x - (P.γ v - P.γ u) = P.γ u + P.γ (x-v) by rw [map_sub]; abel]
    have heq : ‖P.γ u + P.γ (x-v)‖ = ‖P.γ (x-v-u)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, hnorm, sq, sq]
    rw [heq]
    exact cancel (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) he (norm_nonneg _) htest

/-- Additive form of the spectral window bound. -/
theorem residual {a b ρ ε : ℝ} (ha : a < ρ) (hb : ρ < b) (he : 0 ≤ ε)
    (x : V) (hr : ∀ y, |P.a x y - ρ * inner ℝ (P.γ x) (P.γ y)| ≤ ε * ‖P.γ y‖) :
    ∃ z ∈ window P a b, ‖P.γ x - z‖ ≤ ε / (ρ-a) + ε / (b-ρ) := by
  obtain ⟨z,hz,h⟩ := sharp_residual P ha hb he x hr
  refine ⟨z,hz,h.trans ?_⟩
  rcases min_choice (ρ-a) (b-ρ) with hmin|hmin <;> rw [hmin]
  · exact le_add_of_nonneg_right (div_nonneg he (sub_nonneg.mpr hb.le))
  · exact le_add_of_nonneg_left (div_nonneg he (sub_nonneg.mpr ha.le))

/-- One-sided gap estimate for every normalized vector in a trial subspace. -/
theorem subspace_error {a b ρ ε : ℝ} (ha : a < ρ) (hb : ρ < b) (he : 0 ≤ ε)
    (U : Submodule ℝ V)
    (hr : ∀ x ∈ U, ‖P.γ x‖ = 1 → ∀ y,
      |P.a x y - ρ * inner ℝ (P.γ x) (P.γ y)| ≤ ε * ‖P.γ y‖)
    (x : V) (hx : x ∈ U) (hn : ‖P.γ x‖ = 1) :
    Metric.infDist (P.γ x) (window P a b : Set W) ≤ ε / (ρ-a) + ε / (b-ρ) := by
  obtain ⟨z,hz,he'⟩ := residual P ha hb he x (hr x hx hn)
  rw [← dist_eq_norm] at he'
  exact (Metric.infDist_le_dist_of_mem hz).trans he'

end ShapeAnalysis.Cluster
