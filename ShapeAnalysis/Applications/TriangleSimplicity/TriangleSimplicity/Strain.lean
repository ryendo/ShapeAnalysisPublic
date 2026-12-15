import TriangleSimplicity.Doublet

/-! The normalized traceless part of the affine pullback metric. -/
noncomputable section
open Real ShapeAnalysis ShapeAnalysis.Triangle
namespace TriangleSimplicity.Doublet

def denom (x y : ℝ) := y^2 + (x-1/2)^2 + 3/4
def scale (x y : ℝ) := denom x y / (2*y^2)
def dev (x y : ℝ) := y^2 + (x-1/2)^2 - 3/4
def strain (x y : ℝ) := √((dev x y)^2 + 3*(x-1/2)^2) / denom x y

theorem strain_pos {T : Triangle} {x y} (p : Chart T x y) : 0 < strain x y := by
  have hp : 0 < denom x y := by unfold denom; positivity
  apply div_pos (Real.sqrt_pos.mpr ?_) hp
  by_cases he : x = 1/2
  · have hd : dev x y ≠ 0 := by
      unfold dev
      rw [he,sub_self]
      simpa [sub_eq_zero] using p.puncture.resolve_left (not_ne_iff.mpr he)
    linarith [sq_pos_of_ne_zero hd,sq_nonneg (x-1/2)]
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he),sq_nonneg (dev x y)]

theorem strain_le {x y : ℝ} (hd : denom x y ≤ 1.754*y) : strain x y ≤ 0.158 := by
  have hp : 0 < denom x y := by unfold denom; positivity
  rw [strain,div_le_iff₀ hp]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have he : (dev x y)^2 + 3*(x-1/2)^2 = (denom x y)^2 - 3*y^2 := by
    unfold dev denom; ring
  rw [he]
  linarith only [pow_le_pow_left₀ hp.le hd 2,sq_nonneg y]

theorem geometry {T : Triangle} {x y : ℝ} (p : Chart T x y) (h : 1.478 ≤ y/x) :
    0 < scale x y ∧ 0 < strain x y ∧ strain x y ≤ 0.158 := by
  have hx : 0 < x := by linarith [p.half]
  have hy := (le_div_iff₀ hx).mp h
  have hu : y ≤ 0.867 := by nlinarith [p.half,p.disk]
  have hl : x ≤ 0.57 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 1.478*x by positivity) hy 2
    nlinarith [p.disk]
  have hd : denom x y ≤ 1.754*y := by
    unfold denom
    have h₁ := mul_nonneg (sub_nonneg.mpr p.half) (sub_nonneg.mpr hl)
    have h₂ := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1.754-y-1.478*x by linarith)
    linarith only [h₁,h₂,p.half]
  have := p.height
  exact ⟨div_pos (by unfold denom; positivity) (by positivity),strain_pos p,strain_le hd⟩

/-- The anisotropic matrix on the doublet has two opposite eigenvalues.
Here a,b give the normalized, trace-free part of the metric. -/
theorem matrix {a b t : ℝ} (h : a^2+b^2 = 1) :
    let p := 6561/400*(a+√3*b)
    let q := 6561/400*(b-√3*a)
    (t-p)*(t+p)-q^2 = (t-splitRate)*(t+splitRate) := by
  dsimp [splitRate]
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linear_combination -(6561/400:ℝ)^2 * ((a^2+b^2)*e + 4*h)

end TriangleSimplicity.Doublet
