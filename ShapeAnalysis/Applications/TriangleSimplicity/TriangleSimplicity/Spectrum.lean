import ShapeAnalysis.Spectrum.Triangles
import ShapeAnalysis.Spectrum.ModeCount
import Mathlib.Analysis.Normed.Affine.Simplex

/-! One-based ordered levels, with multiplicity, of the open Euclidean triangle. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry
namespace TriangleSimplicity

def SimpleSecond (T : Triangle) : Prop :=
  Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) (eigenvalue T 2)) = 1

def Gaps (T : Triangle) : Prop :=
  eigenvalue T 1 < eigenvalue T 2 ∧ eigenvalue T 2 < eigenvalue T 3

def MainStatement : Prop := ∀ T : Triangle, ¬ T.Equilateral → SimpleSecond T

theorem simple_iff (T : Triangle) : SimpleSecond T ↔ Gaps T := by
  let P := SpecGeo.compactProblem (domain T)
  let r := eigenvalue T 2
  have lo : eigenvalue T 1 < r ↔ 1 ≤ P.countLT r :=
    P.level_lt_iff ⟨1, SpecGeo.valid _ _⟩ r
  have hi : eigenvalue T 3 ≤ r ↔ 3 ≤ P.countLE r :=
    P.level_le_iff ⟨3, SpecGeo.valid _ _⟩ r
  have hk : P.countLT r < 2 ∧ 2 ≤ P.countLE r :=
    (P.level_eq_iff ⟨2, SpecGeo.valid _ _⟩ r).mp rfl
  have hj : P.countLE r = P.countLT r +
      Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) r) := P.band_jump r
  change Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) r) = 1 ↔
    eigenvalue T 1 < r ∧ r < eigenvalue T 3
  rw [lo, ← not_le, hi]
  omega

theorem gaps_of_proportional {T U : Triangle} {c : ℝ} (hc : 0 < c)
    (h : ∀ i, eigenvalue U i = eigenvalue T i / c) (hg : Gaps U) : Gaps T := by
  unfold Gaps at *
  simpa only [h, div_lt_div_iff_of_pos_right hc] using hg

theorem gaps_reindex (T : Triangle) (σ : Equiv.Perm (Fin 3)) : Gaps (T.reindex σ) ↔ Gaps T := by
  simp only [Gaps, eigenvalue_reindex]

theorem gaps_scale (T : Triangle) (c : ℝ) (hc : 0 < c) :
    Gaps (scale T c hc) ↔ Gaps T := by
  simp only [Gaps, eigenvalue_scale, div_lt_div_iff_of_pos_right (sq_pos_of_pos hc)]

end TriangleSimplicity
