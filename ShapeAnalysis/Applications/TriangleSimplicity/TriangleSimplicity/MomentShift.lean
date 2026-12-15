import TriangleSimplicity.MomentInverse
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open Finset
variable {n : ℕ}
theorem shift_x (f : State) (g : Id → ℝ) (hn : n ≤ 11) :
    (∑ i ∈ ix n, coordM (dir e0 f) i * g i) =
      ∑ i ∈ ix 10, coordM (valueZero Ω f) i * (-((i.1:ℝ)+1)) *
        (if (dxZ i).1+(dxZ i).2 ≤ n then g (dxZ i) else 0) := by
  rw [← sum_subset (filter_subset (fun i : Id => 0 < i.1) (ix n)) (by
    intro i hi hn
    have e : i.1 = 0 := Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    simp [coordM,weak_x,e,dx])]
  symm
  rw [← sum_subset (filter_subset (fun i : Id => (dxZ i).1+(dxZ i).2 ≤ n) (ix 10))
    (by intro i hi he; rw [if_neg (fun h => he (mem_filter.mpr ⟨hi,h⟩)),mul_zero])]
  apply sum_bij (fun i _ => dxZ i)
  · intro i hi
    exact mem_filter.mpr ⟨ix_iff.mpr (mem_filter.mp hi).2,Nat.succ_pos _⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    simpa [dxZ] using h
  · rintro ⟨a,b⟩ h
    simp only [mem_filter,ix_iff] at h
    exact ⟨(a-1,b),mem_filter.mpr ⟨ix_iff.mpr (by simp; omega),by simp [dxZ]; omega⟩,by simp [dxZ]; omega⟩
  intro i hi
  rw [if_pos (mem_filter.mp hi).2]
  simp only [coordM,dxZ,weak_x,dx,Nat.add_sub_cancel,real_inner_smul_right]
  push_cast; ring

theorem shift_y (f : State) (g : Id → ℝ) (hn : n ≤ 11) :
    (∑ i ∈ ix n, coordM (dir e1 f) i * g i) =
      ∑ i ∈ ix 10, coordM (valueZero Ω f) i * (-((i.2:ℝ)+1)) *
        (if (dyZ i).1+(dyZ i).2 ≤ n then g (dyZ i) else 0) := by
  rw [← sum_subset (filter_subset (fun i : Id => 0 < i.2) (ix n)) (by
    intro i hi hn
    have e : i.2 = 0 := Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    simp [coordM,weak_y,e,dy])]
  symm
  rw [← sum_subset (filter_subset (fun i : Id => (dyZ i).1+(dyZ i).2 ≤ n) (ix 10))
    (by intro i hi he; rw [if_neg (fun h => he (mem_filter.mpr ⟨hi,h⟩)),mul_zero])]
  apply sum_bij (fun i _ => dyZ i)
  · intro i hi
    exact mem_filter.mpr ⟨ix_iff.mpr (mem_filter.mp hi).2,Nat.succ_pos _⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    simpa [dyZ] using h
  · rintro ⟨a,b⟩ h
    simp only [mem_filter,ix_iff] at h
    exact ⟨(a,b-1),mem_filter.mpr ⟨ix_iff.mpr (by simp; omega),by simp [dyZ]; omega⟩,by simp [dyZ]; omega⟩
  intro i hi
  rw [if_pos (mem_filter.mp hi).2]
  simp only [coordM,dyZ,weak_y,dy,Nat.add_sub_cancel,real_inner_smul_right]
  push_cast; ring

end TriangleSimplicity.Moments
