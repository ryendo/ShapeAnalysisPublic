import TriangleSimplicity.Transport

/-! An explicit uniform corollary with rational endpoints. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle Set
namespace TriangleSimplicity

theorem right_box {x y : ℝ} (hx : x ∈ Icc (0.46:ℝ) 0.54) (hy : y ∈ Icc (0.46:ℝ) 0.54) :
    RightRegion x y := by
  have hs : (small x y)^2 = ((1-2*y)^2 + (2*x-1)^2)/72 :=
    Real.sq_sqrt (by positivity)
  have hl : (large x y)^2 = ((1+2*y)^2 + (2*x-1)^2)/72 :=
    Real.sq_sqrt (by positivity)
  have ex : (2*x-1)^2 ≤ 0.0064 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have ey : (1-2*y)^2 ≤ 0.0064 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]
  have el : 3.6864 ≤ (1+2*y)^2 := by nlinarith [hy.1]
  have h₁ : 0 ≤ small x y := Real.sqrt_nonneg _
  have h₂ : 0 ≤ large x y := Real.sqrt_nonneg _
  have h₃ : 16 * small x y < large x y := by
    apply (sq_lt_sq₀ (by positivity) h₂).mp
    linarith only [hs,hl,ex,ey,el,sq_nonneg (2*x-1)]
  unfold RightRegion
  have hpos := sub_pos.mpr h₃
  linarith only [sq_pos_of_pos hpos, mul_nonneg hpos.le h₁, sq_nonneg (small x y)]

theorem simple_box {T x y} (p : AtApex T x y)
    (hx : x ∈ Icc (0.46:ℝ) 0.54) (hy : y ∈ Icc (0.46:ℝ) 0.54) : SimpleSecond T :=
  simple_right_region p (by linarith [hy.1]) (right_box hx hy)

end TriangleSimplicity
