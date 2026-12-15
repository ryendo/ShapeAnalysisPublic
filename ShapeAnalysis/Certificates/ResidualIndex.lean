import ShapeAnalysis.Spectrum.Temple
import ShapeAnalysis.Certificates.LDL

/-! Verified inertia bounds for paired residuals on a finite family of trials. -/
noncomputable section
open SpectralGeometry Intval2Lean Matrix
namespace ShapeAnalysis.Cluster
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {n : ℕ} (P : CompactVariationalEigenproblem V W)
  (x : Fin n → V) (g : Fin n → W)

private theorem combination (v : Fin n → ℝ) (a : ℝ) :
    Fintype.linearCombination ℝ g v - a • P.γ (Fintype.linearCombination ℝ x v) =
      ∑ i, v i • (g i - a • P.γ (x i)) := by
  simp only [Fintype.linearCombination_apply,map_sum,map_smul,Finset.smul_sum,
    smul_sub,Finset.sum_sub_distrib,smul_comm a]

private theorem form {a b s : ℝ} (A : Reals n n)
    (he : ∀ i j, inner ℝ (g i - a • P.γ (x i)) (g j - b • P.γ (x j)) = s * A i j)
    (v : Fin n → ℝ) :
    inner ℝ (Fintype.linearCombination ℝ g v - a • P.γ (Fintype.linearCombination ℝ x v))
      (Fintype.linearCombination ℝ g v - b • P.γ (Fintype.linearCombination ℝ x v)) =
        s * (v ⬝ᵥ A.mulVec v) := by
  rw [combination,combination,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,he,
    dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A common positive scaling of the matrix is immaterial. Linear
dependence of the trials and zero pivots do not create negative directions. -/
theorem negative_index {a b s : ℝ} (hab : a < b) (hs : 0 < s)
    (hx : ∀ i y, P.a (x i) y = inner ℝ (g i) (P.γ y)) (A : Reals n n)
    (he : ∀ i j, inner ℝ (g i - a • P.γ (x i)) (g j - b • P.γ (x j)) = s * A i j) :
    P.countLE a + Indexed.negIndex A ≤ P.countLT b := by
  obtain ⟨E,hE,hneg⟩ := exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
  rw [Indexed.negIndex,← hE]
  apply subspace_count P hab ((Fintype.linearCombination ℝ x).comp E.subtype)
    (fun v => Fintype.linearCombination ℝ g v.val)
  · intro c y
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
      map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,hx,sum_inner,real_inner_smul_left]
  · intro c hc
    have h := hneg c hc
    simp only [QuadraticMap.restrict_apply, _root_.neg_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply'] at h
    change 0 < -((c : Fin n → ℝ) ⬝ᵥ A.mulVec c) at h
    rw [LinearMap.comp_apply,Submodule.subtype_apply,form P x g A he]
    exact mul_neg_of_pos_of_neg hs (neg_pos.mp h)

/-- An exact LDL factorization certifies a lower bound for the number of
continuous eigenvalues in an open interval, with multiplicity. -/
theorem ldl_count {a b s : ℝ} (hab : a < b) (hs : 0 < s)
    (hx : ∀ i y, P.a (x i) y = inner ℝ (g i) (P.γ y)) (C : Verified.LDL n)
    (he : ∀ i j, inner ℝ (g i - a • P.γ (x i)) (g j - b • P.γ (x j)) =
      s * (C.entry i j : ℝ)) :
    P.countLE a + C.count ≤ P.countLT b := by
  let A : Reals n n := Matrix.of fun i j => (C.entry i j : ℝ)
  rw [← C.inertia A (fun _ _ => rfl)]
  exact negative_index P x g hab hs hx A he

end ShapeAnalysis.Cluster

namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} (Ω : EuclideanDomain d)

/-- The bounding levels may be several ranks away from the target.
The two tests may count different numbers of negative directions. -/
theorem ranked_of_counts (k : SpectralIndex) {p m r t : ℕ} {a b l u : ℝ}
    (hp : ∀ h : 0 < p, level Ω ⟨p,h⟩ ≤ a)
    (hm : b ≤ level Ω ⟨m+1,by omega⟩)
    (hl : (compactProblem Ω).countLE l + r ≤ (compactProblem Ω).countLT b)
    (hu : (compactProblem Ω).countLE a + t ≤ (compactProblem Ω).countLT u)
    (hr : m < k.val + r) (ht : k.val ≤ p + t) :
    level Ω k ∈ Set.Ioo l u := by
  let P := compactProblem Ω
  have hprev : p ≤ P.countLE a := by
    rcases Nat.eq_zero_or_pos p with he|he
    · exact he ▸ Nat.zero_le _
    exact (P.level_le_iff ⟨⟨p,he⟩,valid Ω _⟩ a).mp (hp he)
  have hnext : ¬ m+1 ≤ P.countLT b :=
    fun h => hm.not_gt ((P.level_lt_iff ⟨⟨m+1,by omega⟩,valid Ω _⟩ b).mpr h)
  constructor
  · apply lt_of_not_ge
    intro h
    have hk : k.val ≤ P.countLE l := (P.level_le_iff ⟨k,valid Ω k⟩ l).mp h
    exact hnext ((Nat.succ_le_of_lt hr).trans ((Nat.add_le_add_right hk r).trans hl))
  · exact (P.level_lt_iff ⟨k,valid Ω k⟩ u).mpr
      (ht.trans ((Nat.add_le_add_right hprev t).trans hu))

end ShapeAnalysis.SpecGeo
