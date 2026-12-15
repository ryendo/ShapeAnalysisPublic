import TriangleSimplicity.BandUpper
import TriangleSimplicity.BandLower
import TriangleSimplicity.BandSpaces

/-! Simultaneous bounds on the first excited pair for ten closed intervals
of the dimensionless height. Only the leftmost thin regime uses a different
horizontal scale. -/
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Collapse
variable {T : Triangle} {x y : ℝ}

private theorem margin (p : Chart T x y) (ht : 0.0262 < y) {s : Spec}
    {runs : List Run} {ps : List Ritz.Patch} (hl : cover s 0 runs) (hu : spans s 0 ps)
    (hd : Active s (delta y)) :
    eigenvalue T 2 + 0.4/(delta y)^2 ≤ eigenvalue T 3 := by
  have h := second p ht hd hu
  have k := third p hd hl
  unfold threshold Spec.U at h
  unfold threshold Spec.L at k
  simp only [div_eq_mul_inv] at h k ⊢
  linarith only [h,k]

theorem separated (p : Chart T x y) (ht : 0.0262 < y) (hy : y ≤ 0.3247) :
    eigenvalue T 2 + 0.4/(delta y)^2 ≤ eigenvalue T 3 := by
  have hd := delta_pos p.height
  have hl : 0.14 ≤ delta y := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hd.le (by decide : 3 ≠ 0)).mp
    rw [delta_cube p.height]
    nlinarith
  have hu : delta y ≤ 0.75 := by
    apply (pow_le_pow_iff_left₀ hd.le (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [delta_cube p.height]
    nlinarith [p.height]
  have useBand {s : Spec} {rs : List Run} {ps : List Ritz.Patch}
      (l : cover s 0 rs) (u : spans s 0 ps) (ok : s.ok)
      (next : (s.hi:ℝ)/1000 ≤ delta y → eigenvalue T 2 + 0.4/(delta y)^2 ≤ eigenvalue T 3)
      (low : (s.lo:ℝ)/1000 ≤ delta y) : eigenvalue T 2 + 0.4/(delta y)^2 ≤ eigenvalue T 3 := by
    rcases le_total (delta y) ((s.hi:ℝ)/1000) with h|h
    · exact margin p ht l u ⟨ok,hd,low,h⟩
    exact next h
  refine useBand lower140 upper140 (by decide) ?_ (by norm_num [range140]; linarith only [hl])
  apply useBand lower185 upper185 (by decide)
  apply useBand lower250 upper250 (by decide)
  apply useBand lower335 upper335 (by decide)
  apply useBand lower430 upper430 (by decide)
  apply useBand lower530 upper530 (by decide)
  apply useBand lower610 upper610 (by decide)
  apply useBand lower660 upper660 (by decide)
  apply useBand lower700 upper700 (by decide)
  intro low
  exact margin p ht lower730 upper730 ⟨by decide,hd,low,by norm_num [range730]; linarith only [hu]⟩

end TriangleSimplicity.Band

namespace TriangleSimplicity.Slices
open Collapse

/-- The same lower estimate extends to the interval with left endpoint zero.
Only the bounding potential is evaluated at zero. The height remains positive. -/
theorem third {T : Triangle} {x y : ℝ} (p : Chart T x y) (hy : y ≤ 0.0262) :
    threshold y 21.3 ≤ eigenvalue T 3 := by
  have hd := delta_pos p.height
  have hs : Band.Active Band.range0 (delta y) :=
    ⟨by decide, hd, by norm_num [Band.range0]; exact hd.le,
      by norm_num [Band.range0]; linarith [delta_bound p.height hy]⟩
  have h := Band.third p hs Band.lower0
  norm_num [Band.Spec.L,Band.range0] at h ⊢
  exact h

end TriangleSimplicity.Slices
