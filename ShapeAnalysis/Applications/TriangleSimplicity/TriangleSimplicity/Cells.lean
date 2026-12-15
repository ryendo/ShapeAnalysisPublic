import TriangleSimplicity.Transport

/-! A rational slope chart avoids trigonometric tests at cell boundaries. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM.Reference SpectralGeometry
open Set Real
namespace TriangleSimplicity

private theorem interpolate {K : Set Plane} (h : Convex ℝ K)
    {x y z w t : ℝ} (h₁ : point x y ∈ K) (h₂ : point z w ∈ K)
    (ht : t ∈ Icc 0 1) :
    point ((1-t)*x + t*z) ((1-t)*y + t*w) ∈ K := by
  have H := h h₁ h₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  convert H using 1
  ext i; fin_cases i <;> simp

/-- At fixed slope the smaller apex is on the radial segment. At fixed
abscissa the new apex is above a point on the base, provided v ≤ 1. -/
theorem nested {T U : Triangle} {u v s t : ℝ} (p : AtApex T u (u*s))
    (q : AtApex U v (v*t)) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hs : 0 < s) (hst : s ≤ t) : region T ⊆ region U := by
  let K := convexHull ℝ (range U.points)
  have hK : Convex ℝ K := convex_convexHull _ _
  have a : point 1 0 ∈ K := subset_convexHull ℝ _ ⟨0,q.right⟩
  have b : point 0 0 ∈ K := subset_convexHull ℝ _ ⟨1,q.left⟩
  have c : point v (v*t) ∈ K := subset_convexHull ℝ _ ⟨2,q.apex⟩
  have vpos := hu.trans_le huv
  have tpos := hs.trans_le hst
  have d : point v 0 ∈ K := by simpa using interpolate hK b a (show v ∈ Icc 0 1 from ⟨vpos.le,hv⟩)
  have f : point v (v*s) ∈ K := by
    convert interpolate hK d c (show s/t ∈ Icc 0 1 from
      ⟨by positivity,(div_le_one tpos).mpr hst⟩) using 2 <;> field_simp <;> ring
  have g : point u (u*s) ∈ K := by
    convert interpolate hK b f (show u/v ∈ Icc 0 1 from
      ⟨by positivity,(div_le_one vpos).mpr huv⟩) using 2 <;> field_simp <;> ring
  apply interior_mono
  apply convexHull_min _ hK
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact p.right.symm ▸ a
  · exact p.left.symm ▸ b
  · exact p.apex.symm ▸ g

theorem antitone {T U : Triangle} (h : region T ⊆ region U) (k : SpectralIndex) :
    eigenvalue U k ≤ eigenvalue T k :=
  SpecGeo.level_antitone (domain T) (domain U) h k

def radiusSq (x y : ℝ) := (x-1/2)^2 + (y-Real.sqrt 3/2)^2

theorem near_tip {T : Triangle} {x y : ℝ} (h : Chart T x y)
    (hs : 1.73198 ≤ y/x) : 0 < radiusSq x y ∧ radiusSq x y ≤ (4/100000)^2 := by
  have hx := h.half
  have hy := h.height
  have hd := h.disk
  have hc := (le_div_iff₀ (show 0 < x by linarith)).mp hs
  have h₁ : 0.86599 ≤ y := by linarith
  have h₂ : x ≤ 0.500016 := by
    by_contra! h'
    have h'' : 1.73198 * 0.500016 < y := by linarith
    nlinarith [sq_nonneg (x-0.500016),sq_nonneg (y-1.73198*0.500016)]
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h₃ : y ≤ Real.sqrt 3/2 := by
    nlinarith [Real.sqrt_nonneg 3,sq_nonneg (x-1/2)]
  have h₄ : Real.sqrt 3/2 ≤ 0.866026 := by nlinarith [sq_nonneg (Real.sqrt 3-1.732052)]
  unfold radiusSq
  constructor
  · rcases h.puncture with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    have hn : y ≠ Real.sqrt 3/2 := by intro e; apply h; rw [e,div_pow,hr]; norm_num
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  · have ha : (x-1/2)^2 ≤ (0.000016:ℝ)^2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    have hb : (Real.sqrt 3/2-y)^2 ≤ (0.000036:ℝ)^2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    linarith

end TriangleSimplicity
