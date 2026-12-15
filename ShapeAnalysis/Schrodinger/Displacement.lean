import ShapeAnalysis.Schrodinger.Molecule

/-! Quantitative continuity of the electronic infimum, including at crossings.
The estimate does not need an electronic minimizer or an isolated eigenvalue. -/
noncomputable section
open MeasureTheory Set
namespace ShapeAnalysis.Schrodinger
variable {m n : ℕ} (R S : Nuclei m)

def displacement : ℝ := ∑ j, R.charge j * ‖R.pos j - S.pos j‖

theorem displacement_nonneg : 0 ≤ displacement R S :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (R.nonneg _) (norm_nonneg _)

theorem displacement_symm (hc : S.charge = R.charge) : displacement S R = displacement R S := by
  unfold displacement
  rw [hc]
  exact Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]

theorem kinetic_estimate {v : Space → ℝ} (h : Slice v) :
    (∫ x, kin v x) ≤ 4 * (oneBody R v + R.total^2 * ∫ x, v x^2) := by
  have he (j) := mul_le_mul_of_nonneg_left
    (coulomb_bound (h.reg (R.pos j)).toRegularAt h.mass h.kinetic
      (h.potential (R.pos j)) (2*R.total)) (R.nonneg j)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  simp_rw [show ∀ j, R.charge j * (2 * (2 * R.total) * ∫ x, attraction (R.pos j) v x) =
    4 * R.total * (R.charge j * ∫ x, attraction (R.pos j) v x) from fun j => by ring] at ht
  rw [← Finset.mul_sum, ← Finset.sum_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < R.total from R.positive)
  unfold oneBody Nuclei.total at *
  linarith

theorem slice_move (hc : S.charge = R.charge) {v : Space → ℝ} (h : Slice v) :
    oneBody S v - oneBody R v ≤
      16 * displacement R S * (oneBody R v + R.total^2 * ∫ x, v x^2) := by
  have ht (j : Fin m) : R.charge j * (∫ x, attraction (R.pos j) v x) -
      R.charge j * (∫ x, attraction (S.pos j) v x) ≤
      R.charge j * ‖R.pos j - S.pos j‖ * (4 * ∫ x, kin v x) := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (shifted_attraction (h.reg _) (h.reg _)
      (h.potential _) (h.potential _) h.kinetic) (R.nonneg j)).trans_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => ht j
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  have hk := mul_le_mul_of_nonneg_left (kinetic_estimate R h) (displacement_nonneg R S)
  unfold oneBody displacement at *
  rw [hc]
  linarith

variable {spin : Fin (n+1) → Bool} {u : Wave (n+1)}

theorem electron_move (hc : S.charge = R.charge) (h : Trial spin u) (i : Fin (n+1)) :
    (∫ y, oneBody S (slice u i y)) - (∫ y, oneBody R (slice u i y)) ≤
      16 * displacement R S * ((∫ y, oneBody R (slice u i y)) + R.total^2) := by
  obtain ⟨hi,hm⟩ := slice_mass h i
  have ht := integral_mono_ae ((h.finite S i).sub (h.finite R i))
    (((h.finite R i).add (hi.const_mul (R.total^2))).const_mul (16 * displacement R S))
    ((h.regular i).mono fun y hy => slice_move R S hc hy)
  simp only [Pi.sub_apply,Pi.add_apply] at ht
  rw [integral_sub (h.finite S i) (h.finite R i), integral_const_mul,
    integral_add (h.finite R i) (hi.const_mul _),integral_const_mul,hm,mul_one] at ht
  exact ht

theorem energy_move (hc : S.charge = R.charge) (h : Trial spin u) :
    energy S u - S.repulsion + ((n:ℝ)+1)*R.total^2 ≤
      (1 + 16 * displacement R S) * (energy R u - R.repulsion + ((n:ℝ)+1)*R.total^2) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => electron_move R S hc h i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ht
  have hp : 0 ≤ ∫ x, pairDensity u x := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  unfold energy
  linarith only [ht,mul_nonneg (displacement_nonneg R S) hp]

/-- Each nucleus contributes its charge times its displacement to the error.
Subtract the nuclear repulsion before using the relative estimate. -/
theorem BO.move {v w : ℝ} (hc : S.charge = R.charge) (hr : BO R spin v) (hs : BO S spin w) :
    w - S.repulsion + ((n:ℝ)+1)*R.total^2 ≤
      (1 + 16 * displacement R S) * (v - R.repulsion + ((n:ℝ)+1)*R.total^2) := by
  have hp : 0 < 1 + 16 * displacement R S := by have := displacement_nonneg R S; positivity
  rw [← div_le_iff₀' hp, ← sub_le_iff_le_add, le_sub_iff_add_le]
  apply hr.2.2.2
  rintro _ ⟨f,hf,rfl⟩
  rw [← le_sub_iff_add_le,sub_le_iff_le_add, div_le_iff₀' hp]
  linarith only [BO.upper S hs hf,energy_move R S hc hf]

end ShapeAnalysis.Schrodinger
