import TriangleSimplicity.MomentIndices
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open Finset
variable {n : ℕ} {J : Table} {i j : Id}

def coordM (f : H) (i : Id) := inner ℝ f (m i.1 i.2)

theorem dual_eq (ok : invCheck n J) (hi : i ∈ ix n) (hj : j ∈ ix n) :
    ∑ a ∈ ix n, (J i a:ℝ)*coordM (m j.1 j.2) a = if i=j then h else 0 := by
  have hf : 0 < (fac n:ℝ) := by
    unfold fac
    exact_mod_cast Nat.factorial_pos (2*n+2)
  apply mul_left_cancel₀ hf.ne'
  rw [mul_sum]
  have v := congrArg (Int.cast (R := ℝ)) (inv_eq ok hj hi)
  push_cast at v
  calc
    _ = (∑ a ∈ ix n, (gramZ n j a:ℝ)*J i a)*h := by
      rw [sum_mul]
      refine sum_congr rfl fun a ha => ?_
      unfold coordM
      linear_combination -(J i a:ℝ)*gram_eq hj ha
    _ = _ := by
      rw [v]; by_cases e : i=j
      · simp [e]
      · simp [e,Ne.symm e]

theorem form_dual (ok : invCheck n J) (f : H) {q : H} (hq : q ∈ P n) :
    ∑ i ∈ ix n, ∑ j ∈ ix n, (J i j:ℝ)*coordM f i*coordM q j =
      h*inner ℝ f q := by
  induction hq using Submodule.span_induction with
  | mem q he =>
    obtain ⟨a,b,ha,rfl⟩ := he
    let k := (a,b)
    have hk : k ∈ ix n := ix_iff.mpr ha
    have aux (i : Id) (hi : i ∈ ix n) :
        (∑ j ∈ ix n, (J i j:ℝ)*coordM f i*coordM (m a b) j) =
          (if i=k then h else 0)*coordM f i := by
      rw [← dual_eq ok hi hk,sum_mul]
      exact sum_congr rfl fun j _ => mul_right_comm _ _ _
    rw [sum_congr rfl aux,sum_eq_single_of_mem k hk (fun i _ hi => by simp [hi]),if_pos rfl]
    rfl
  | zero => simp [coordM]
  | add a b _ _ ha hb =>
    unfold coordM at *
    simp only [inner_add_left,inner_add_right,mul_add,sum_add_distrib,ha,hb]
  | smul c a _ ha =>
    unfold coordM at *
    simp only [real_inner_smul_left,real_inner_smul_right]
    simp_rw [mul_left_comm _ c,← mul_sum,ha]

theorem proj_pair (ok : invCheck n J) (f g : H) :
    h*inner ℝ (proj n f) (proj n g) =
    ∑ i ∈ ix n, ∑ j ∈ ix n, (J i j:ℝ)*coordM f i*coordM g j := by
  rw [project (proj_mem n g),← form_dual ok f (proj_mem n g)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  simp only [coordM,project (mem (ix_iff.mp hj))]

end TriangleSimplicity.Moments
