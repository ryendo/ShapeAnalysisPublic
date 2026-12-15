import ShapeAnalysis.Schrodinger.Molecule
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A radial lower estimate on the repulsion of all electron pairs.
The Cauchy kernel is a Gram matrix of decaying exponentials. Its diagonal
must be subtracted because the Hamiltonian has no self-interactions. -/
noncomputable section
open MeasureTheory Set
namespace ShapeAnalysis.Schrodinger.Screening

private def lap (r t : ℝ) := Real.exp (-r*t)

private theorem lap_int {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fun t => lap r t * lap s t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), lap r t * lap s t) = (r+s)⁻¹ := by
  have h : -(r+s) < 0 := by linarith
  simp_rw [lap,← Real.exp_add,show ∀ t : ℝ, -r*t + -s*t = -(r+s)*t by intro; ring]
  exact ⟨integrableOn_exp_mul_Ioi h 0,by rw [integral_exp_mul_Ioi h]; rw [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]⟩

variable {n : ℕ}

/-- Compare the full quadratic form against a single exponential at scale b. -/
theorem cauchy_kernel (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    {b : ℝ} (hb : 0 < b) (a : ℝ) :
    2*a * (∑ i, (r i + b)⁻¹) ≤ (∑ i, ∑ j, (r i + r j)⁻¹) + a^2 * (b+b)⁻¹ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f := fun i j t => lap (r i) t * lap (r j) t
  let g := fun i t => lap (r i) t * lap b t
  let k := fun t => lap b t * lap b t
  have fi (i j) : Integrable (f i j) μ := (lap_int (hr i) (hr j)).1
  have gi (i) : Integrable (g i) μ := (lap_int (hr i) hb).1
  have ki : Integrable k μ := (lap_int hb hb).1
  have fi' (i) := integrable_finsetSum Finset.univ fun j _ => fi i j
  have H : (∫ t, 2*a * (∑ i, g i t) ∂μ) ≤
      ∫ t, (∑ i, ∑ j, f i j t) + a^2*k t ∂μ := by
    apply integral_mono ((integrable_finsetSum _ fun i _ => gi i).const_mul _)
      ((integrable_finsetSum _ fun i _ => fi' i).add (ki.const_mul _))
    intro t
    simp only [Pi.add_apply,f,g,k,← Finset.mul_sum,← Finset.sum_mul]
    nlinarith only [sq_nonneg ((∑ i, lap (r i) t) - a * lap b t)]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => gi i),
    integral_add (integrable_finsetSum _ fun i _ => fi' i) (ki.const_mul _),
    integral_const_mul,integral_finsetSum _ (fun i _ => fi' i)] at H
  simp_rw [fun i => integral_finsetSum Finset.univ (fun j _ => fi i j),
    show ∀ i, (∫ t, g i t ∂μ) = (r i+b)⁻¹ from fun i => (lap_int (hr i) hb).2,
    show ∀ i j, (∫ t, f i j t ∂μ) = (r i+r j)⁻¹ from fun i j => (lap_int (hr i) (hr j)).2,
    show (∫ t, k t ∂μ) = (b+b)⁻¹ from (lap_int hb hb).2] at H
  exact H

private theorem split_pairs (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  let g := fun i j => if i < j then f i j else 0
  have h (i j) : f i j = (if i = j then f i j else 0) + g i j + g j i := by
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [g,hij,hij.ne,not_lt.mpr hij.le]
    · simp [g,hij]
    · simp [g,hij,hij.ne',not_lt.mpr hij.le,hs j i]
  have hg (i) : ∑ j, g i j = ∑ j ∈ Finset.Ioi i, f i j := by
    rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) by ext; simp,Finset.sum_filter]
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) + g i j + g j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [Finset.sum_comm (f := fun i j => g j i)]
      simp_rw [hg]
      ring

/-- The diagonal correction is one quarter of each unscreened potential. -/
theorem pair_lower (x : Config n) (c : Space) (hx : Function.Injective x)
    (hc : ∀ i, x i ≠ c) {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∑ i, (a * (‖x i-c‖ + b)⁻¹ - 1/4 * ‖x i-c‖⁻¹)) ≤
      (∑ i, ∑ j ∈ Finset.Ioi i, ‖x i-x j‖⁻¹) + a^2/(4*b) := by
  let r := fun i => ‖x i-c‖
  have hr (i) : 0 < r i := norm_pos_iff.mpr (sub_ne_zero.mpr (hc i))
  have h := cauchy_kernel r hr hb a
  rw [split_pairs (fun i j => (r i+r j)⁻¹) (by intro i j; rw [add_comm])] at h
  have he (i) : (r i+r i)⁻¹ = 1/2 * (r i)⁻¹ := by rw [← two_mul,mul_inv_rev]; ring
  simp_rw [he,← Finset.mul_sum] at h
  have hp : (∑ i, ∑ j ∈ Finset.Ioi i, (r i + r j)⁻¹) ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, ‖x i-x j‖⁻¹ := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)))
    exact (norm_sub_le_norm_sub_add_norm_sub (x i) c (x j)).trans_eq
      (by rw [norm_sub_rev c])
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  rw [show a^2 / (4*b) = a^2 * (b+b)⁻¹ / 2 by field_simp; ring]
  unfold r at *
  linarith only [hp,h]

end ShapeAnalysis.Schrodinger.Screening
