import ShapeAnalysis.Schrodinger.CompactOrbital

/-! A Slater trial with disjoint orbital supports. After fixing all but
one electron, at most one permutation can contribute to the remaining
function. This avoids expansion of the integrated determinant. -/
noncomputable section
open MeasureTheory Function Set Metric
namespace ShapeAnalysis.Schrodinger.CompactOrbital

structure Packing (n : ℕ) where
  center : Config n
  rad : Fin n → ℝ
  pos : ∀ i, 0 < rad i
  apart : ∀ i j, i ≠ j → rad i + rad j < ‖center i-center j‖

namespace Packing
variable {n : ℕ} (P : Packing n)
private def sign (σ : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign σ : ℤ) : ℝ)
private def term (σ : Equiv.Perm (Fin n)) (x : Config n) :=
  sign σ * ∏ i, bump (P.rad (σ i)) (P.center (σ i)) (x i)

def wave (x : Config n) := ∑ σ : Equiv.Perm (Fin n), P.term σ x

def fits (σ : Equiv.Perm (Fin n)) (x : Config n) :=
  ∀ i, ‖x i-P.center (σ i)‖ ≤ P.rad (σ i)

theorem unique {i j : Fin n} {z : Space}
    (hi : ‖z-P.center i‖ ≤ P.rad i) (hj : ‖z-P.center j‖ ≤ P.rad j) : i = j := by
  by_contra h
  have he := norm_sub_le_norm_sub_add_norm_sub (P.center i) z (P.center j)
  rw [norm_sub_rev (P.center i) z] at he
  exact (P.apart i j h).not_ge (he.trans (add_le_add hi hj))

private theorem term_fits (σ : Equiv.Perm (Fin n)) {x : Config n} (h : P.term σ x ≠ 0) :
    P.fits σ x := by
  have he := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
  exact fun i => (inside (P.pos _) (he i (Finset.mem_univ i))).le

private theorem nonzero : P.wave P.center ≠ 0 := by
  unfold wave
  rw [Finset.sum_eq_single 1]
  · apply mul_ne_zero
    · norm_num [sign]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact at_center (P.pos _) _
  · intro σ _ hσ
    by_contra h
    apply hσ
    apply Equiv.Perm.ext
    intro i
    apply P.unique (P.term_fits σ h i)
    simpa using (P.pos i).le
  · simp

private theorem compact_set : IsCompact {x | ∃ σ, P.fits σ x} := by
  rw [show {x | ∃ σ, P.fits σ x} = ⋃ σ, {x | P.fits σ x} by ext; simp]
  refine isCompact_iUnion fun σ => ?_
  have hc := isCompact_pi_infinite (fun i => isCompact_closedBall
    (P.center (σ i)) (P.rad (σ i)))
  simpa only [mem_closedBall,dist_eq_norm,fits] using hc

theorem occupied {x : Config n} (hx : x ∈ tsupport P.wave) : ∃ σ, P.fits σ x := by
  refine closure_minimal (s := support P.wave) ?_ P.compact_set.isClosed hx
  intro y hy
  by_contra hn
  apply hy
  exact Finset.sum_eq_zero fun σ _ => by_contra fun h => hn ⟨σ,P.term_fits σ h⟩

theorem core {m : ℕ} (R : Nuclei m)
    (hR : ∀ i j, P.rad i < ‖R.pos j-P.center i‖) : Core R P.wave := by
  refine ⟨?_,?_,?_,?_⟩
  · apply ContDiff.sum
    intro σ _
    unfold term
    apply contDiff_const.mul
    exact contDiff_prod fun i _ => (smooth _ _).comp (contDiff_apply ℝ Space i)
  · exact P.compact_set.of_isClosed_subset (isClosed_tsupport _) (fun _ hx => P.occupied hx)
  · intro x hx
    obtain ⟨σ,hσ⟩ := P.occupied hx
    constructor
    · intro i j he
      exact σ.injective (P.unique (hσ i) (he.symm ▸ hσ j))
    · intro i j he
      have hb := hσ i
      rw [he] at hb
      exact (hR _ _).not_ge hb
  · intro i j hij y
    unfold wave
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => P.term σ y),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change P.term σ (y ∘ Equiv.swap i j) = -P.term (σ * Equiv.swap i j) y
    unfold term
    rw [← Equiv.prod_comp (Equiv.swap i j)
      (fun k => bump (P.rad (σ k)) (P.center (σ k)) ((y ∘ Equiv.swap i j) k))]
    simp [sign,map_mul,Equiv.Perm.sign_swap hij,Function.comp_apply]

variable (Q : Packing (n+1))

/-- All slices of this determinant are multiples of an individual orbital. -/
theorem single_slice (c : ℝ) (i : Fin (n+1)) (y : Config n) :
    ∃ j d, ∀ z, slice (fun x => c * Q.wave x) i y z = d * bump (Q.rad j) (Q.center j) z := by
  let e := fun z => (MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm (z,y)
  have ei (z) : e z i = z := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have other (j) (hj : j ≠ i) (z w) : e z j = e w j := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  by_cases h : ∃ σ z, Q.term σ (e z) ≠ 0
  swap
  · push Not at h
    refine ⟨i,0,fun z => ?_⟩
    change c * (∑ σ, Q.term σ (e z)) = _
    simp [h]
  obtain ⟨σ,w,hs⟩ := h
  have vanish (τ : Equiv.Perm (Fin (n+1))) (hne : τ ≠ σ) (z) : Q.term τ (e z) = 0 := by
    by_contra ht
    have he (j) (hj : j ≠ i) : τ j = σ j := by
      have h' := Q.term_fits τ ht j
      rw [other j hj z w] at h'
      exact Q.unique h' (Q.term_fits σ hs j)
    apply hne
    apply Equiv.Perm.ext
    intro j
    by_cases hj : j = i
    swap
    · exact he j hj
    subst j
    obtain ⟨k,hk⟩ := σ.surjective (τ i)
    by_cases hi : k = i
    · exact hi ▸ hk.symm
    exact False.elim (hi (τ.injective ((he k hi).trans hk)))
  refine ⟨σ i,c * (sign σ * ∏ j ∈ Finset.univ.erase i,
    bump (Q.rad (σ j)) (Q.center (σ j)) (e w j)),fun z => ?_⟩
  change c * (∑ τ, Q.term τ (e z)) = _
  rw [Finset.sum_eq_single σ (fun τ _ hn => vanish τ hn z) (by simp),term,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),ei]
  have he : (∏ j ∈ Finset.univ.erase i, bump (Q.rad (σ j)) (Q.center (σ j)) (e z j)) =
      ∏ j ∈ Finset.univ.erase i, bump (Q.rad (σ j)) (Q.center (σ j)) (e w j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [other j (Finset.mem_erase.mp hj).1 z w]
  rw [he]
  ring

theorem normalized {m : ℕ} (R : Nuclei m) (hR : ∀ i j, Q.rad i < ‖R.pos j-Q.center i‖)
    (spin : Fin (n+1) → Bool) :
    ∃ c : ℝ, Trial spin (fun x => c * Q.wave x) :=
  ((Q.core R hR).normalize_scalar Q.nonzero spin).imp fun _ hc => hc.1

end Packing
end ShapeAnalysis.Schrodinger.CompactOrbital
