import ShapeAnalysis.Numerics.FEM.Lattice
import ShapeAnalysis.Numerics.FEM.Quarters
import ShapeAnalysis.Numerics.FEM.CellLoads
import ShapeAnalysis.Numerics.FEM.ReferenceArea

/-! Iterated four-way subdivision with a certified data constant at every depth. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM
namespace Frame

def leaf (F : Frame) : (n : ℕ) → Fin (4^n) → Frame
  | 0, _ => F
  | n+1, j => (F.quarter ((address n j).1)).leaf n ((address n j).2)

variable (F : Frame)

theorem leaf_measure (n : ℕ) :
    (Triangle.domain F.triangle).measure = Measure.sum (fun j : Fin (4^n) =>
      (Triangle.domain (F.leaf n j).triangle).measure) := by
  induction n generalizing F with
  | zero => simp [Measure.sum_fintype,leaf]
  | succ n ih =>
    let μ := fun i j => (Triangle.domain ((F.quarter i).leaf n j).triangle).measure
    calc
      _ = Measure.sum (fun i => Measure.sum (μ i)) := by
        rw [F.quarter_measure]
        exact congrArg Measure.sum (funext fun i => ih _)
      _ = _ := (Measure.sum_sum μ).trans (Measure.sum_comp_equiv (address n)
        (fun p => μ p.1 p.2)).symm

theorem leaf_length (n : ℕ) (j : Fin (4^n)) (i k : Fin 3) :
    ‖(F.leaf n j).vertex i - (F.leaf n j).vertex k‖ = ‖F.vertex i - F.vertex k‖ / 2^n := by
  induction n generalizing F with
  | zero => simp [leaf]
  | succ n ih =>
    rw [leaf,ih,F.half_length,pow_succ]
    ring

def grid (n : ℕ) : Cells (Triangle.domain F.triangle) (4^n) where
  cell j := Triangle.domain (F.leaf n j).triangle
  convex _ := Triangle.region_convex _
  split := F.leaf_measure n

theorem grid_width {h : ℝ} (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ h) (n : ℕ) :
    (F.grid n).Width (h / 2^n) := by
  intro j x hx y hy
  refine (F.leaf n j).edge_bound (fun i k => ?_) hx hy
  rw [F.leaf_length]
  exact div_le_div_of_nonneg_right (hd i k) (by positivity)

/-- The load projection cost decreases by a factor four in the squared estimate.
No hypothesis on the dimension of the conforming trial space occurs here. -/
theorem grid_data {h : ℝ} (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ h)
    (n : ℕ) (w : zeroGraph (Triangle.domain F.triangle)) :
    ∃ z, ‖valueZero _ w - (F.grid n).load z‖^2 ≤ (h^2 / 4^n) * ‖gradZero _ w‖^2 := by
  have e : (h / 2^n)^2 = h^2 / 4^n := by rw [div_pow,← pow_mul,mul_comm n,pow_mul]; norm_num
  rw [← e]
  exact (F.grid n).approximation (F.grid_width hd n) w

end Frame

namespace Reference

theorem edges (i j : Fin 3) : ‖frame.vertex i - frame.vertex j‖ ≤ √18 := by
  rw [Real.le_sqrt (norm_nonneg _) (by norm_num),EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [frame,Real.norm_eq_abs]

theorem refined_data (n : ℕ) (w : zeroGraph domain) :
    ∃ z : Fin (4^n) → ℝ,
      ‖valueZero _ w - (frame.grid n).load z‖^2 ≤ (18 / 4^n) * ‖gradZero _ w‖^2 := by
  simpa only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 18)] using frame.grid_data edges n w

end Reference
end ShapeAnalysis.FEM
