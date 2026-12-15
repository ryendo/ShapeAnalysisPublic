import TriangleSimplicity.MomentPolygon
import TriangleSimplicity.MomentLower
import TriangleSimplicity.MomentUpper
import TriangleSimplicity.MomentPairs
import TriangleSimplicity.MomentSign1
import TriangleSimplicity.MomentSign2
import TriangleSimplicity.MomentSign3
import TriangleSimplicity.MomentSign4
import TriangleSimplicity.MomentSign5

/-! A single pair of trial functions and a single pair of moment constraints. -/
noncomputable section
namespace TriangleSimplicity.Moments

def fixed : Space :=
  ⟨plane fixedTrial,
   (upper_ok (x := 500) (y := 95000) (t := 867)
     paircc_eq paircd_eq pairdd_eq (by decide +kernel)).inj, cut fixedCut⟩

private theorem test {x y t : ℤ} {A : Table}
    (s : signCheck (lowerZ inv9 inv10 inv11 fixedCut x y t) A)
    (b : allowed x y t) (u : bound x y t paircc paircd pairdd) :
    Vertex fixed ((x:ℝ)/1000) (((x:ℝ)/1000)^2+(y:ℝ)/1000000) ((t:ℝ)/20) :=
  ⟨(upper_ok paircc_eq paircd_eq pairdd_eq u).le,
   certified_lower checked9 checked10 checked11 (sign_ok s) b⟩

theorem pentagon : Pentagon fixed := by
  constructor <;> unfold Fits
  · convert test sign1 (by decide) (by decide +kernel) using 1 <;> norm_num
  · convert test sign2 (by decide) (by decide +kernel) using 1 <;> norm_num
  · convert test sign3 (by decide) (by decide +kernel) using 1 <;> norm_num
  · convert test sign4 (by decide) (by decide +kernel) using 1 <;> norm_num
  · convert test sign5 (by decide) (by decide +kernel) using 1 <;> norm_num

end TriangleSimplicity.Moments
