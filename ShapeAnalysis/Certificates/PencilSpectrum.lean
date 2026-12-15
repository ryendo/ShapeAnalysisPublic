import ShapeAnalysis.Certificates.Intval2Lean

/-! Ordered roots of a symmetric definite pencil and exact inertia tests. -/
noncomputable section
open Intval2Lean Matrix Set
open scoped MatrixOrder Matrix
namespace ShapeAnalysis.Verified
variable {n : ℕ}

private theorem first_le {v w : Fin (n+1) → ℝ} (hv : Monotone v)
    (h : ∀ t, (∏ i, (v i - t)) = ∏ i, (w i - t)) : v 0 ≤ w 0 := by
  have e := h (w 0)
  rw [Finset.prod_eq_zero (f := fun i => w i - w 0) (Finset.mem_univ 0) (sub_self _)] at e
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp e
  exact (hv (Fin.zero_le i)).trans_eq (sub_eq_zero.mp hi)

private theorem unique_factors {v w : Fin n → ℝ} (hv : Monotone v) (hw : Monotone w)
    (h : ∀ t, (∏ i, (v i - t)) = ∏ i, (w i - t)) : v = w := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have h₀ := le_antisymm (first_le hv h) (first_le hw (fun t => (h t).symm))
    have ht : ∀ t : ℝ, (∏ i : Fin n, (v i.succ - t)) = ∏ i : Fin n, (w i.succ - t) := by
      let S := {t : ℝ | (∏ i : Fin n, (v i.succ - t)) = ∏ i : Fin n, (w i.succ - t)}
      have hs : IsClosed S := by unfold S; apply isClosed_eq <;> fun_prop
      have hsub : {v 0}ᶜ ⊆ S := by
        intro t ht
        have he := h t
        rw [Fin.prod_univ_succ,Fin.prod_univ_succ (fun i => w i - t),← h₀] at he
        exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht)) he
      exact fun t => closure_minimal hsub hs (dense_compl_singleton (v 0) t)
    have he : (fun i : Fin n => v i.succ) = (fun i : Fin n => w i.succ) :=
      ih (fun _ _ h => hv (Fin.succ_le_succ_iff.mpr h))
        (fun _ _ h => hw (Fin.succ_le_succ_iff.mpr h)) ht
    exact funext (Fin.cases h₀ (fun i => congrFun he i))

/-- Cancellation of a common root uses continuity at that root. It also
works when the root occurs repeatedly. -/
theorem OrderedRoots.unique {P : Pencil n} {v w : Fin n → ℝ}
    (hv : OrderedRoots P v) (hw : OrderedRoots P w) : v = w :=
  unique_factors hv.1 hw.1 fun t => mul_left_cancel₀ P.mass.det_pos.ne'
    ((hv.2 t).symm.trans (hw.2 t))

namespace Pencil
variable (P : Pencil n)

/-- Coordinates in which the mass form is Euclidean. -/
structure Diagonalization where
  basis : Reals n n
  diag : Fin n → ℝ
  invertible : IsUnit basis
  stiffness : Indexed.congruence P.A basis = diagonal diag
  mass : Indexed.congruence P.B basis = 1

/-- The same square-root reduction used by Intval2Lean for a single box
gives a common basis for every spectral shift. -/
def reduce : P.Diagonalization := by
  let S := CFC.sqrt P.B
  have hs : S * S = P.B := by simpa [S,pow_two] using CFC.sq_sqrt P.B P.mass.posSemidef.nonneg
  have hu : IsUnit S := isUnit_of_mul_isUnit_left (hs.symm ▸ P.mass.isUnit : IsUnit (S * S))
  have hdet := (isUnit_iff_isUnit_det S).mp hu
  have he : S.IsHermitian := (CFC.sqrt_nonneg P.B).posSemidef.isHermitian
  have hm : Indexed.congruence P.B S⁻¹ = 1 := by
    rw [Indexed.congruence,he.inv.eq,← hs,← Matrix.mul_assoc,nonsing_inv_mul S hdet,
      Matrix.one_mul,mul_nonsing_inv S hdet]
  let H := Indexed.congruence P.A S⁻¹
  have hh : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ P.symmetric
  let U : Reals n n := hh.eigenvectorUnitary
  have ho : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have hU : IsUnit U := isUnit_of_mul_isUnit_right (ho.symm ▸ isUnit_one)
  refine ⟨S⁻¹ * U,hh.eigenvalues,((isUnit_nonsing_inv_iff).mpr hu).mul hU,?_,?_⟩
  · have ha : Uᴴ * H * U = diagonal hh.eigenvalues := hh.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [H,Indexed.congruence,conjTranspose_mul,Matrix.mul_assoc] using ha
  · trans Uᴴ * Indexed.congruence P.B S⁻¹ * U
    · simp only [Indexed.congruence,conjTranspose_mul,Matrix.mul_assoc]
    · rw [hm,Matrix.mul_one,ho]

theorem shifted (t : ℝ) :
    Indexed.congruence (P.A - t • P.B) P.reduce.basis = diagonal (fun i => P.reduce.diag i - t) := by
  trans Indexed.congruence P.A P.reduce.basis - t • Indexed.congruence P.B P.reduce.basis
  · simp [Indexed.congruence,Matrix.mul_sub,Matrix.sub_mul]
  rw [P.reduce.stiffness,P.reduce.mass]
  ext i j
  by_cases h : i = j <;> simp [h]

def values := P.reduce.diag ∘ Tuple.sort P.reduce.diag

theorem ordered : OrderedRoots P P.values := by
  refine ⟨Tuple.monotone_sort _,fun t => ?_⟩
  have h := congrArg Matrix.det (P.shifted t)
  have b := congrArg Matrix.det P.reduce.mass
  simp only [Indexed.congruence,det_mul,det_diagonal,det_one] at h b
  unfold values
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp (Tuple.sort P.reduce.diag) (fun i => P.reduce.diag i - t),← h]
  linear_combination -(P.A - t • P.B).det * b

theorem ranked_iff (i : Fin n) (s : Box) :
    Indexed.RankedEigenvalue P.A P.B i s ↔ s.Holds (P.values i) := by
  refine ⟨?_,fun hs => ⟨P.values,P.ordered.1,P.ordered.2,hs⟩⟩
  rintro ⟨v,hv,hd,hi⟩
  rwa [← OrderedRoots.unique (v := v) ⟨hv,hd⟩ P.ordered]

theorem lower_iff (i : Fin n) (t : ℝ) :
    Indexed.negIndex (P.A - t • P.B) ≤ i.val ↔ t ≤ P.values i := by
  rw [← Indexed.neg_congruence _ _ P.reduce.invertible,P.shifted,Indexed.neg_diagonal]
  simp only [sub_neg]
  let e := Tuple.sort P.reduce.diag
  have hm := P.ordered.1
  constructor
  · intro h
    by_contra! hl
    have hi := ncard_le_ncard_of_injOn (s := Iic i) (t := {j | P.reduce.diag j < t})
      e (fun j hj => (hm hj).trans_lt hl) e.injective.injOn
    rw [← Finset.coe_Iic,ncard_coe_finset,Fin.card_Iic] at hi
    omega
  intro h
  rw [← Fin.card_Iio i,← ncard_coe_finset,Finset.coe_Iio]
  apply ncard_le_ncard_of_injOn e.symm _ e.symm.injective.injOn
  intro j hj
  rw [mem_Iio]
  apply lt_of_not_ge
  intro hle
  have he : P.values (e.symm j) = P.reduce.diag j := congrArg P.reduce.diag (e.apply_symm_apply j)
  exact (not_lt_of_ge (h.trans ((hm hle).trans_eq he))) hj

theorem upper_iff (i : Fin n) (t : ℝ) :
    Indexed.negIndex (t • P.B - P.A) ≤ n - 1 - i.val ↔ P.values i ≤ t := by
  have hs : Indexed.congruence (t • P.B - P.A) P.reduce.basis =
      diagonal (fun j => t - P.reduce.diag j) := by
    rw [← neg_sub,Indexed.congruence,Matrix.mul_neg,Matrix.neg_mul,← Indexed.congruence,
      P.shifted,Matrix.diagonal_neg]
    congr 1
    funext j
    simp
  rw [← Indexed.neg_congruence _ _ P.reduce.invertible,hs,Indexed.neg_diagonal]
  simp only [sub_neg]
  let e := Tuple.sort P.reduce.diag
  have hm := P.ordered.1
  constructor
  · intro h
    by_contra! hl
    have hi := ncard_le_ncard_of_injOn (s := Ici i) (t := {j | t < P.reduce.diag j})
      e (fun j hj => hl.trans_le (hm hj)) e.injective.injOn
    rw [← Finset.coe_Ici,ncard_coe_finset,Fin.card_Ici] at hi
    omega
  intro h
  rw [← Fin.card_Ioi i,← ncard_coe_finset,Finset.coe_Ioi]
  apply ncard_le_ncard_of_injOn e.symm _ e.symm.injective.injOn
  intro j hj
  rw [mem_Ioi]
  apply lt_of_not_ge
  intro hle
  have he : P.values (e.symm j) = P.reduce.diag j := congrArg P.reduce.diag (e.apply_symm_apply j)
  exact (not_lt_of_ge ((he.symm.trans_le (hm hle)).trans h)) hj

end Pencil
end ShapeAnalysis.Verified
