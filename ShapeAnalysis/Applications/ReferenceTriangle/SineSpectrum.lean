import ShapeAnalysis.Applications.ReferenceTriangle.SineShift
import ShapeAnalysis.Spectrum.SineCount

/-! The full ordered Dirichlet spectrum on the reference triangle. -/
noncomputable section
open Set Real MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Sine

open SineCount

def family : SpecGeo.ModeFamily domain (ℕ × ℕ) where
  admissible i := 0 < i.2 ∧ i.2 < i.1
  energy i := frequency i.1 i.2
  state i := state i.1 i.2
  solution i _ := solution i.1 i.2
  nonzero _ h := vec_ne h.1 h.2
  orthogonal _ _ h g e := orthogonal h.1 h.2 g.1 g.2 e
  total w h := total w fun m n hn hm => h (m,n) ⟨hn,hm⟩

theorem frequency_eq (m n : ℕ) :
    frequency m n = ((m^2+n^2 : ℕ):ℝ) * π^2 / 9 := by
  unfold frequency k
  ring

private theorem compare (m N : ℕ) :
    (m:ℝ) * π^2 / 9 ≤ (N:ℝ) * π^2 / 9 ↔ m ≤ N := by
  rw [div_le_div_iff_of_pos_right (by norm_num),mul_le_mul_iff_left₀ (by positivity),
    Nat.cast_le]

/-- An integer-only test for the counting function of the continuum spectrum. -/
theorem level_le_iff (i : SpectralIndex) (N : ℕ) :
    Triangle.eigenvalue frame.triangle i ≤ (N:ℝ)*π^2/9 ↔ i.val ≤ count N := by
  rw [← card]
  apply family.level_le_iff
  rintro ⟨m,n⟩
  change (m,n) ∈ pairs N ↔ (0 < n ∧ n < m) ∧ frequency m n ≤ _
  rw [mem_pairs,frequency_eq,compare]

/-- No simplicity assumption or bound on the index is needed. -/
theorem exact_level (i : SpectralIndex) :
    Triangle.eigenvalue frame.triangle i = (radiusSq i.val : ℝ)*π^2/9 := by
  obtain ⟨⟨m,n⟩,_,h⟩ := family.exists_energy i
  change Triangle.eigenvalue frame.triangle i = frequency m n at h
  rw [frequency_eq] at h
  refine le_antisymm ((level_le_iff _ _).mpr (radiusSq_le_iff.mp le_rfl)) ?_
  rw [h,compare,radiusSq_le_iff]
  exact (level_le_iff i _).mp h.le

/-- Checking the two adjacent counts certifies all occurrences of a value. -/
theorem exact_iff (i : SpectralIndex) (N : ℕ) :
    Triangle.eigenvalue frame.triangle i = (N:ℝ)*π^2/9 ↔
      count (N-1) < i.val ∧ i.val ≤ count N := by
  rw [exact_level]
  refine Iff.trans ?_ (radiusSq_eq_iff (N := N) (k := i.val) i.property)
  exact ⟨fun h => le_antisymm ((compare _ _).mp h.le) ((compare _ _).mp h.ge),
    fun h => by rw [h]⟩

theorem exact_second : Triangle.eigenvalue frame.triangle 2 = 10*π^2/9 := by
  simpa using (exact_iff 2 10).mpr (by decide +kernel)

theorem exact_third : Triangle.eigenvalue frame.triangle 3 = 13*π^2/9 := by
  simpa using (exact_iff 3 13).mpr (by decide +kernel)

theorem exact_fourth : Triangle.eigenvalue frame.triangle 4 = 17*π^2/9 := by
  simpa using (exact_iff 4 17).mpr (by decide +kernel)

theorem double_65 (i : SpectralIndex) :
    Triangle.eigenvalue frame.triangle i = 65*π^2/9 ↔ i.val = 19 ∨ i.val = 20 := by
  have h := exact_iff i 65
  rw [show count (65-1) = 18 by decide +kernel,show count 65 = 20 by decide +kernel] at h
  simpa using h.trans (by omega : 18 < i.val ∧ i.val ≤ 20 ↔ i.val = 19 ∨ i.val = 20)

theorem exact_1025 : Triangle.eigenvalue frame.triangle 1025 = 2722*π^2/9 := by
  simpa using (exact_iff 1025 2722).mpr (by decide +kernel)

end ShapeAnalysis.FEM.Reference.Sine
