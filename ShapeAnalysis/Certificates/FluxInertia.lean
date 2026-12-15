import ShapeAnalysis.Certificates.ResidualIndex

/-! A two-sided spectral count using a conforming trial and an equilibrated
flux. The flux need not be a gradient. -/
noncomputable section
open Set SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix
namespace ShapeAnalysis.Verified

private theorem square_bound {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u v : V) (p q s : W)
    (hm : inner ℝ u v = 0) (he : inner ℝ p q = 0)
    (hl : inner ℝ p p ≤ a * inner ℝ u u) (hh : b * inner ℝ v v ≤ inner ℝ q q)
    (hp : inner ℝ s p = inner ℝ u u) (hq : inner ℝ s q = inner ℝ v v) :
    0 ≤ inner ℝ (p+q) (p+q) - (a+b)*inner ℝ (u+v) (u+v) + a*b*inner ℝ s s := by
  simp only [inner_add_left,inner_add_right,real_inner_comm p q,real_inner_comm u v,he,hm]
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [zero_mul,real_inner_self_eq_norm_sq] at hl
    have hz : p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg p])
    rw [hz,inner_zero_right] at hp
    rw [← hp,hz,inner_zero_left]
    linarith only [hh]
  have hb := h.trans hab
  apply nonneg_of_mul_nonneg_right _ (mul_pos h hb)
  have hs := real_inner_self_nonneg (x := (a*b) • s - b • p - a • q)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm s p,real_inner_comm s q,real_inner_comm p q,he,hp,hq] at hs
  linear_combination hs + mul_le_mul_of_nonneg_left hl (mul_nonneg hb.le (sub_nonneg.mpr hab.le))
    + mul_le_mul_of_nonneg_left hh (mul_nonneg ha (sub_nonneg.mpr hab.le))

variable {d n : ℕ} {Ω : EuclideanDomain d}
local notation "M" => valueZero Ω
local notation "D" => gradZero Ω
local notation "P" => SpecGeo.compactProblem Ω

private theorem exclude {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (x : zeroGraph Ω) (s : EuclideanGradL2 Ω)
    (h : ∀ y, inner ℝ s (D y) = inner ℝ (M x) (M y))
    (hn : inner ℝ (D x) (D x) - (a+b)*inner ℝ (M x) (M x) + a*b*inner ℝ s s < 0)
    (u : zeroGraph Ω) (hu : u ∈ (P).spectralBand (Iic a)) :
    (P).γ (x-u) ∉ (Cluster.below P b)ᗮ := by
  intro ho
  have hm : (P).massBand a ≤ Cluster.below P b :=
    Submodule.map_mono ((P).band_mono (Iic_subset_Iio.mpr hab))
  have hh := Submodule.orthogonal_le hm ho
  have hz : inner ℝ (D u) (D (x-u)) = 0 := Cluster.orthogonal P hu hh
  have hy : inner ℝ (M u) (M (x-u)) = 0 :=
    (Submodule.mem_orthogonal _ _).mp hh ((P).γ u) ⟨u,hu,rfl⟩
  have ht : M x = M u + M (x-u) := by rw [← map_add,add_sub_cancel]
  have hp := h u
  have hq := h (x-u)
  rw [ht,inner_add_left,real_inner_comm (M u) (M (x-u)),hy,add_zero] at hp
  rw [ht,inner_add_left,hy,zero_add] at hq
  apply hn.not_ge
  have hs := square_bound ha hab _ _ _ _ s hy hz
    (by rw [real_inner_self_eq_norm_sq (M u)]; exact (P).band_bound (s := Iic a) (fun _ h => h) hu)
    (by rw [real_inner_self_eq_norm_sq (M (x-u))]; exact Cluster.outside P ho) hp hq
  rwa [← map_add,← map_add,add_sub_cancel] at hs

/-- The negative index counts eigenvalues strictly between the two shifts. -/
theorem flux_count (x : Fin n → zeroGraph Ω) (s : Fin n → EuclideanGradL2 Ω)
    (h : ∀ i y, inner ℝ (s i) (D y) = inner ℝ (M (x i)) (M y))
    {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 0 < r) (C : LDL n)
    (he : ∀ i j, inner ℝ (D (x i)) (D (x j)) - (a+b)*inner ℝ (M (x i)) (M (x j)) +
      a*b*inner ℝ (s i) (s j) = r * (C.entry i j : ℝ)) :
    (P).countLE a + C.count ≤ (P).countLT b := by
  let A : Reals n n := Matrix.of fun i j => (C.entry i j : ℝ)
  rw [← C.inertia A (fun _ _ => rfl)]
  obtain ⟨E,hE,hneg⟩ := exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
  rw [Indexed.negIndex,← hE]
  apply Cluster.count_of_exclusion P hab ((Fintype.linearCombination ℝ x).comp E.subtype)
  intro c hc
  apply exclude ha hab _ (Fintype.linearCombination ℝ s c.val)
  · intro y
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
      map_sum,map_smul,sum_inner,real_inner_smul_left,h]
  have hh := hneg c hc
  simp only [QuadraticMap.restrict_apply, _root_.neg_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply'] at hh
  change 0 < -((c : Fin n → ℝ) ⬝ᵥ A.mulVec c) at hh
  refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hr (neg_pos.mp hh))
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
    map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    dotProduct,mulVec,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = r * (c.val i * ((C.entry i j : ℝ) * c.val j))
  rw [real_inner_comm (D (x i)) (D (x j)), real_inner_comm (M (x i)) (M (x j)),
    real_inner_comm (s i) (s j)]
  linear_combination (c.val i * c.val j) * he i j

end ShapeAnalysis.Verified
