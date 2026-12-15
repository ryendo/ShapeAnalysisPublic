import TriangleSimplicity.MomentLayers
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi


structure Shape (x y : ℝ) : Prop where
  half : 1/2 ≤ x
  pos : 0 < y

/-- The second parameter is the square of the height. -/
def coeff (x y : ℝ) := max 1 (x^2+y)/(4*y)
def density (x y a b : ℝ) := (x^2+y)*a^2-2*x*a*b+b^2
def Q (x y : ℝ) (a b : H) :=
  (x^2+y)*inner ℝ a a - 2*x*inner ℝ a b + inner ℝ b b

private theorem variance {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t ≤ 1)
    (a b : ℝ) : 4*(s*a^2+t*b^2-(s*a+t*b)^2) ≤
      max (a^2) (max (b^2) ((a-b)^2)) := by
  let l := min 0 (min a b)
  let r := max 0 (max a b)
  have ha : l ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hb : l ≤ b := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc : a ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : b ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hz : 0 ≤ r := le_max_left _ _
  have hl : l ≤ 0 := min_le_left _ _
  apply le_trans (b := (r-l)^2)
  · linarith only [sq_nonneg (2*(s*a+t*b)-r-l),
      mul_nonneg hs (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha)),
      mul_nonneg ht (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hb)),
      mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hz (neg_nonneg.mpr hl))]
  have e₁ : a^2 ≤ max (a^2) (max (b^2) ((a-b)^2)) := le_max_left _ _
  have e₂ : b^2 ≤ max (a^2) (max (b^2) ((a-b)^2)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have e₃ : (a-b)^2 ≤ max (a^2) (max (b^2) ((a-b)^2)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  rcases show r = 0 ∨ r = a ∨ r = b from
    (max_choice (0:ℝ) (max a b)).imp_right fun h => (max_choice a b).imp h.trans h.trans with f|f|f <;>
    rcases show l = 0 ∨ l = a ∨ l = b from
      (min_choice (0:ℝ) (min a b)).imp_right fun h => (min_choice a b).imp h.trans h.trans with g|g|g <;>
    rw [f,g] <;> linarith only [e₁,e₂,e₃,sq_nonneg a]

variable {x y : ℝ}

theorem simplex {p} (hp : p ∈ region E) :
    0 ≤ u p ∧ 0 ≤ v p ∧ u p+v p ≤ 1 := by
  have e : Integral.chart (u p) (v p) = p := by
    have := hpos
    ext i
    fin_cases i <;> simp [Integral.chart,u,v] <;> field_simp; ring
  have h := (Integral.chart_inside (u p) (v p)).mp (e.symm ▸ hp)
  exact ⟨h.2.1.le,h.1.1.le,by linarith [h.2.2]⟩

theorem point_bound (s : Shape x y) {p : Plane} (hp : p ∈ region E) (a b g k : ℝ) :
    2*(g*Bx p a b+k*By p a b) - (a*Bx p a b+b*By p a b) ≤
      coeff x y * density x y g k := by
  obtain ⟨ha,hb,hc⟩ := simplex hp
  have hy := s.pos
  have he : 0 ≤ density x y g k := by
    unfold density
    linarith only [mul_nonneg hy.le (sq_nonneg g),sq_nonneg (k-x*g)]
  have hu := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (x^2+y)) he
  have hv := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (x^2+y)) he
  have hm : max (g^2) (max (k^2) ((g-k)^2))*y ≤ max 1 (x^2+y)*density x y g k := by
    rw [max_mul_of_nonneg _ _ hy.le,max_mul_of_nonneg _ _ hy.le]
    refine max_le (le_trans ?_ hu) (max_le (le_trans ?_ hv) (le_trans ?_ hv))
    · unfold density; linarith only [sq_nonneg (k-x*g)]
    · unfold density; linarith only [sq_nonneg ((x^2+y)*g-x*k)]
    · have h := mul_nonneg (show 0 ≤ 2*x-1 by linarith [s.half]) he
      unfold density at h ⊢
      linarith only [h,sq_nonneg ((x^2+y-x)*g+(1-x)*k)]
  have h := (mul_le_mul_of_nonneg_right (variance ha hb hc g k) hy.le).trans hm
  have h₁ := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hc)) (sq_nonneg (g-a))
  have h₂ := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hc)) (sq_nonneg (k-b))
  have h₃ := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((g-a)-(k-b)))
  unfold coeff Bx By
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,mul_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) hy.le]

end TriangleSimplicity.Moments
