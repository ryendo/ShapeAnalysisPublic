import ShapeAnalysis.Schrodinger.ScreenedCoulomb
import ShapeAnalysis.Schrodinger.WaterNegative

/-! A lower bound on the interacting continuum problem, retaining both
the electron repulsion and the exact geometry-dependent nuclear cost. -/
noncomputable section
open MeasureTheory Set
namespace ShapeAnalysis.Schrodinger.Screening

variable {m n : ℕ} {R : Nuclei m} {s : Fin (n+1) → Bool} {u : Wave (n+1)}

private theorem weighted_slice (ht : R.total = 10) {v : Space → ℝ} (h : Slice v) :
    -180 * (∫ x, v x^2) ≤ 10 * oneBody R v +
      ∑ j, R.charge j * (∫ x, density charge radius (R.pos j) v x) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (screened_coulomb h (R.pos j)) (R.nonneg j)
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hs
  rw [← Finset.sum_mul,← Finset.sum_mul] at hs
  unfold Nuclei.total at ht
  rw [ht] at hs
  simp_rw [show ∀ j, R.charge j * (10 * ∫ x, attraction (R.pos j) v x) =
      10 * (R.charge j * ∫ x, attraction (R.pos j) v x) from fun j => by ring,
    ← Finset.mul_sum] at hs
  unfold oneBody
  linarith only [hs]

private theorem electron_lower (ht : R.total = 10) (h : Trial s u) (i : Fin (n+1)) :
    -180 ≤ 10 * (∫ y, oneBody R (slice u i y)) +
      ∑ j, R.charge j * (∫ y, sliced charge radius (R.pos j) u i y) := by
  obtain ⟨hi,hm⟩ := slice_mass h i
  have hg (j) := (sliced_int h radius_pos charge (R.pos j) i).const_mul (R.charge j)
  have hk := (h.finite R i).const_mul 10
  have he := integral_mono_ae (hi.const_mul (-180))
    (hk.add (integrable_finsetSum Finset.univ fun j _ => hg j))
    ((h.regular i).mono fun _ hy => weighted_slice ht hy)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,hm,mul_one,integral_add hk (integrable_finsetSum _ fun j _ => hg j),
    integral_const_mul,integral_finsetSum _ fun j _ => hg j] at he
  simp_rw [integral_const_mul] at he
  exact he

/-- Charge ten, arbitrary nuclei, electron number and spin assignment. -/
theorem energy_screened (ht : R.total = 10) (h : Trial s u) :
    R.repulsion - (18*((n:ℝ)+1) + 21025/128) ≤ energy R u := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => electron_lower ht h i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm] at he
  simp_rw [← Finset.mul_sum] at he
  have hp := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (pair_integral h radius_pos charge (R.pos j)) (R.nonneg j)
  rw [← Finset.sum_mul,show (∑ j, R.charge j) = 10 from ht,
    show charge^2/(4*radius) = 21025/128 by norm_num [charge,radius]] at hp
  unfold energy
  linarith only [he,hp]

end ShapeAnalysis.Schrodinger.Screening

namespace ShapeAnalysis.Schrodinger.Water
variable {x : Space}

theorem screened_lower (hx : x ∈ shapes) :
    (system x).repulsion - 44065/128 ≤ value x := by
  apply (value_spec hx).2.2.2
  rintro _ ⟨u,hu,rfl⟩
  have ht : (system x).total = 10 := by norm_num [Nuclei.total,system,Fin.sum_univ_succ]
  have he := Screening.energy_screened ht hu
  norm_num at he
  linarith only [he]

theorem screened_optimum : optimum ∈ Ico (-(44065/128)) 0 := by
  refine ⟨optimum_spec.1.2 ?_,optimum_neg⟩
  rintro _ ⟨y,hy,rfl⟩
  have hp : 0 ≤ (system y).repulsion :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      div_nonneg (mul_nonneg ((system y).nonneg _) ((system y).nonneg _)) (norm_nonneg _)
  linarith only [hp,screened_lower hy]

end ShapeAnalysis.Schrodinger.Water
