import TriangleSimplicity.Band
import TriangleSimplicity.Third
import TriangleSimplicity.Lift

/-! Physical triangle corollaries of the estimates for the unit-base chart. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle
namespace TriangleSimplicity

/-- Quantitative separation without any spectral or numerical premise.
The physical gap is at least 0.8/(2y)^(4/3). -/
theorem thin_margin {T x y} (p : Chart T x y) (hy : y ≤ 0.0262) :
    eigenvalue T 2 + 0.8/(Collapse.delta y)^2 ≤ eigenvalue T 3 := by
  have h := Gluing.second p hy
  have k := Slices.third p hy
  unfold Collapse.threshold at h k
  simp only [div_eq_mul_inv] at h k ⊢
  linarith only [h,k]

theorem thin_gap {T x y} (p : Chart T x y) (hy : y ≤ 0.0262) :
    eigenvalue T 2 < eigenvalue T 3 := by
  have hd := Collapse.delta_pos p.height
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (thin_margin p hy)

theorem simple_thin {T x y} (p : Chart T x y) (hy : y ≤ 0.0262) :
    SimpleSecond T := (simple_iff_upper_gap T).mpr (thin_gap p hy)

/-- Uniform bound through the last interval of the fixed-width trial family. -/
theorem band_margin {T x y} (p : Chart T x y) (hy : y ≤ 0.3247) :
    eigenvalue T 2 + 0.4/(Collapse.delta y)^2 ≤ eigenvalue T 3 := by
  rcases le_or_gt y 0.0262 with h|h
  · exact (add_le_add_right (div_le_div_of_nonneg_right
      (by norm_num : (0.4:ℝ) ≤ 0.8) (sq_nonneg _)) _).trans (thin_margin p h)
  exact Band.separated p h hy

theorem band_gap {T x y} (p : Chart T x y) (hy : y ≤ 0.3247) :
    eigenvalue T 2 < eigenvalue T 3 := by
  have hd := Collapse.delta_pos p.height
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (band_margin p hy)

theorem simple_band {T x y} (p : Chart T x y) (hy : y ≤ 0.3247) :
    SimpleSecond T := (simple_iff_upper_gap T).mpr (band_gap p hy)

/-- No restrictions on orientation, size or choice of vertices. -/
theorem simple_of_thin {T : Triangle} (h : Thin T) : SimpleSecond T := by
  obtain ⟨U,x,y,p,hg,hh⟩ := normalize_with_height T h.not_equilateral
  exact (simple_iff T).mpr (hg ⟨First.gap U,band_gap p (hh h)⟩)

private theorem heron_compare {a b c s t u : ℝ} (hc : 0 ≤ c) (he : c ≤ u)
    (hp : 4*t^2*u^2 - (t^2+u^2-s^2)^2 = 4*b^2*c^2 - (b^2+c^2-a^2)^2)
    (h : 4*b^2*c^2 - (b^2+c^2-a^2)^2 ≤ 4*0.3247^2*c^4) :
    4*t^2*u^2 - (t^2+u^2-s^2)^2 ≤ 4*0.3247^2*u^4 :=
  hp.trans_le (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc he _) (by norm_num)))

/-- It suffices to check one base, even if it is not a longest side.
Here a, b, c are the lengths opposite vertices 1, 0, 2 respectively. -/
theorem thin_of_base (T : Triangle)
    (h : let a := dist (T.points 0) (T.points 2)
         let b := dist (T.points 1) (T.points 2)
         let c := dist (T.points 0) (T.points 1)
         4*b^2*c^2 - (b^2+c^2-a^2)^2 ≤ 4*0.3247^2*c^4) : Thin T := by
  dsimp only at h
  intro i j k
  by_cases e : i = j
  · subst j; intro _ _; simp
  by_cases f : i = k
  · subst k; intro _ _
    rw [dist_self,dist_comm (T.points j)]
    nlinarith [show 0 ≤ dist (T.points i) (T.points j)^4 by positivity]
  by_cases g : j = k
  · subst k; intro _ _
    rw [dist_self]
    simp
    positivity
  intro h₁ h₂
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
      dist_comm (T.points 2) (T.points 1), dist_comm (T.points 2) (T.points 0),
      dist_comm (T.points 1) (T.points 0)] at h₁ h₂ ⊢
    refine heron_compare dist_nonneg ?_ ?_ h
    · first | exact le_rfl | exact h₂ | exact h₁.trans h₂
    ring

theorem simple_of_base (T : Triangle)
    (h : let a := dist (T.points 0) (T.points 2)
         let b := dist (T.points 1) (T.points 2)
         let c := dist (T.points 0) (T.points 1)
         4*b^2*c^2 - (b^2+c^2-a^2)^2 ≤ 4*0.3247^2*c^4) : SimpleSecond T :=
  simple_of_thin (thin_of_base T h)

end TriangleSimplicity
