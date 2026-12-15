import ShapeAnalysis.Schrodinger.SeparatedTrial
import ShapeAnalysis.Schrodinger.Water

/-! Place one compact orbital at oxygen. The other nine occupy separate
balls of radius R that recede to infinity. All ten particles remain in
the normalized trial at every finite R. -/
noncomputable section
open Set MeasureTheory Function ShapeAnalysis.Schrodinger.CompactOrbital
namespace ShapeAnalysis.Schrodinger.Water.Packets

private def axis : Space := !₂[1,0,0]

private theorem axis_norm : ‖axis‖ = 1 := by
  have he : ‖axis‖^2 = 1 := by simp [axis,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  nlinarith [norm_nonneg axis]

private def point (R : ℝ) (i : Fin 10) := ((i.val:ℝ)*3*R) • axis
private def size (R : ℝ) (i : Fin 10) : ℝ := if i = 0 then 1/2 else R
variable {R : ℝ} (hR : 1 ≤ R)

include hR in
private theorem separated {i j : Fin 10} (hne : i ≠ j) :
    3*R ≤ ‖point R i-point R j‖ := by
  unfold point
  rw [← sub_smul,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,le_abs]
  rcases lt_or_gt_of_ne hne with h|h
  · right
    have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ R)]
  · left
    have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ R)]

include hR in
private theorem small (i : Fin 10) : size R i ≤ R := by unfold size; split <;> linarith

def pack : Packing 10 where
  center := point R
  rad := size R
  pos := fun i => by unfold size; split <;> linarith
  apart := fun i j hne => by linarith only [separated hR hne,small hR i,small hR j,hR]

theorem first_center : (pack hR).center 0 = 0 := by simp [pack,point]
theorem first_rad : (pack hR).rad 0 = 1/2 := by simp [pack,size]
theorem rest_rad {j : Fin 10} (hj : j ≠ 0) : (pack hR).rad j = R := if_neg hj

private def auxiliary (R : ℝ) : Nuclei 1 where
  pos := fun _ => (-3*R) • axis
  charge := fun _ => 1
  nonneg := by intros; norm_num
  positive := by simp

theorem admissible : ∃ c : ℝ, Trial spin (fun x => c * (pack hR).wave x) := by
  apply (pack hR).normalized (auxiliary R)
  intro i j
  change size R i < ‖(-3*R) • axis - point R i‖
  unfold point
  rw [← sub_smul,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,lt_abs]
  right
  have hh : 0 ≤ R := by linarith
  have h : 0 ≤ (i.val:ℝ)*3*R := by positivity
  linarith [small hR i]

variable {c : ℝ} {u : Wave 10}

theorem covered (hu : ∀ x, u x = c * (pack hR).wave x) {x : Config 10} (hx : u x ≠ 0) :
    (∃ i, ‖x i‖ ≤ 1/2) ∧ ∀ i j, i ≠ j → R ≤ ‖x i-x j‖ := by
  rw [hu] at hx
  obtain ⟨σ,hσ⟩ := (pack hR).occupied
    (subset_tsupport _ (show x ∈ support (pack hR).wave from right_ne_zero_of_mul hx))
  constructor
  · obtain ⟨i,hi⟩ := σ.surjective 0
    exact ⟨i,by simpa [hi,first_center,first_rad] using hσ i⟩
  · intro i j hij
    have h1 : ‖point R (σ i)-x i‖ ≤ R :=
      (norm_sub_rev _ _).trans_le ((hσ i).trans (small hR _))
    have h2 : ‖x j-point R (σ j)‖ ≤ R := (hσ j).trans (small hR _)
    linarith only [separated hR (σ.injective.ne hij),h1,h2,
      norm_sub_le_norm_sub_add_norm_sub (point R (σ i)) (x i) (point R (σ j)),
      norm_sub_le_norm_sub_add_norm_sub (x i) (x j) (point R (σ j))]

theorem pairs_upper (h : Trial spin u) (hu : ∀ x, u x = c * (pack hR).wave x) :
    (∫ x, pairDensity u x) ≤ 100/R := by
  have hp : 0 < R := by linarith
  have he : (∫ x, pairDensity u x) ≤ ∫ x, (100/R) * u x^2 := by
    apply integral_mono h.pairs (h.mass.const_mul _)
    intro x
    by_cases hx : u x = 0
    · simp [pairDensity,hx]
    have hh (i : Fin 10) : (∑ j ∈ Finset.Ioi i, ‖x i-x j‖⁻¹) ≤ 10/R := by
      calc
        _ ≤ ∑ _j ∈ Finset.Ioi i, R⁻¹ :=
          Finset.sum_le_sum fun j hj =>
            inv_anti₀ hp ((covered hR hu hx).2 i j (Finset.mem_Ioi.mp hj).ne)
        _ ≤ ∑ _j : Fin 10, R⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
        _ = 10/R := by norm_num [div_eq_mul_inv]
    unfold pairDensity
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans_eq
    norm_num
    ring
  rwa [integral_const_mul,h.unit,mul_one] at he

end ShapeAnalysis.Schrodinger.Water.Packets
