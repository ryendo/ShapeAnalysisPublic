import TriangleSimplicity.Realize
import TriangleSimplicity.WaveForms
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Gluing
open Collapse
variable {T : Triangle} {x y : ℝ}

/-- The thin scale localizes near the tip. For the next bands a fixed
fraction of each wing makes the trial energy a polynomial after rescaling. -/
def width (y : ℝ) := if y ≤ 0.0262 then delta y else 3/8

theorem width_pos {y : ℝ} (h : 0 < y) : 0 < width y := by
  unfold width
  split
  · exact delta_pos h
  norm_num

theorem width_bound {y : ℝ} (hy : 0 < y) : width y ≤ 0.375 := by
  unfold width
  split
  · exact (delta_bound hy (by assumption)).trans (by norm_num)
  norm_num

def left (x : ℝ) := 1+(2*x-1)
def right (x : ℝ) := 1-(2*x-1)
def L (x y : ℝ) (q : Plane) := (x-q 0)/(width y*left x)
def R (x y : ℝ) (q : Plane) := (q 0-x)/(width y*right x)
def Vt (y : ℝ) (q : Plane) := q 1/y

theorem lp (p : Chart T x y) : 0 < left x := by unfold left; linarith [p.half]
theorem rp (p : Chart T x y) : 0 < right x := by unfold right; linarith [p.lt_one]

theorem direction (p : Chart T x y) (q : Plane) : L x y q ≤ 0 ∨ R x y q ≤ 0 := by
  rcases le_total x (q 0) with h|h
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (mul_pos (width_pos p.height) (lp p)).le)
  exact Or.inr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (mul_pos (width_pos p.height) (rp p)).le)

theorem smoothL (x y) : ContDiff ℝ ∞ (L x y) := by unfold L; fun_prop
theorem smoothR (x y) : ContDiff ℝ ∞ (R x y) := by unfold R; fun_prop
theorem smoothV (y) : ContDiff ℝ ∞ (Vt y) := by unfold Vt; fun_prop

/-- Saturated horizontal variable and the two distances to the
horizontal and sloping sides. Their sum is the local section height. -/
def sat (n : ℕ) (t : ℝ) := step n t - step n (t-1)
def roof (x y : ℝ) (n : ℕ) (q : Plane) :=
  1 - width y*(step n (2*L x y q) + step n (2*R x y q))
def bottom (y : ℝ) (n : ℕ) (q : Plane) := step n (Vt y q)
def span (x y : ℝ) (n : ℕ) (q : Plane) :=
  bottom y n q + step n (roof x y n q - Vt y q)
def safe (x y : ℝ) (n : ℕ) (q : Plane) :=
  span x y n q + step n (1/8 - span x y n q)
def amplitude (x y : ℝ) (P Q : ℝ → ℝ) (n : ℕ) (q : Plane) :=
  P (sat n (L x y q)) + Q (sat n (R x y q)) - P 0
def approx (x y : ℝ) (P Q : ℝ → ℝ) (n : ℕ) (q : Plane) :=
  Fibre.wave (amplitude x y P Q n q) (safe x y n q) (bottom y n q)

theorem rate_lower (n : ℕ) : 100 ≤ rate (n+100) := by
  unfold rate; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

theorem step_zero (n : ℕ) {t : ℝ} (ht : t ≤ 0) : step n t = 0 :=
  ramp_zero ((mul_nonpos_of_nonneg_of_nonpos (rate_pos _).le ht).trans zero_le_one)

theorem step_eq (n : ℕ) {t : ℝ} (ht : 0.02 ≤ t) : step n t = t :=
  ramp_id (show 2 ≤ rate (n+100) * t by nlinarith [rate_lower n])

theorem floor_span (x y n q) : 0.1 ≤ safe x y n q := by
  by_cases h : 0.1 ≤ span x y n q
  · exact h.trans (le_add_of_nonneg_right (ramp_bounds _ _).1)
  rw [safe,step_eq n (by linarith : 0.02 ≤ 1/8-span x y n q)]
  linarith

theorem good_roof (T : Triangle) (x y : ℝ) : Good T (roof x y) :=
  (Good.const T 1).sub ((Good.const T (width y)).mul
    (((Good.base T (contDiff_const.mul (smoothL x y))).positive).add (Good.base T (contDiff_const.mul (smoothR x y))).positive))

theorem good_safe (T : Triangle) (x y : ℝ) : Good T (safe x y) := by
  have hv := Good.base T (smoothV y)
  have hs : Good T (span x y) :=
    hv.positive.add (((good_roof T x y).sub hv).positive)
  exact hs.add ((Good.const T (1/8)).sub hs).positive

theorem good_approx (T : Triangle) (x y : ℝ) {P Q : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) : Good T (approx x y P Q) := by
  have satG {F : Plane → ℝ} (hF : ContDiff ℝ ∞ F) :
      Good T (fun n q => sat n (F q)) :=
    (Good.base T hF).positive.sub ((Good.base T hF).sub (Good.const T 1)).positive
  have ha : Good T (amplitude x y P Q) :=
    (((satG (smoothL x y)).apply_smooth hP).add
      ((satG (smoothR x y)).apply_smooth hQ)).sub (Good.const T (P 0))
  have hg := good_safe T x y
  have h₁ := hg.post (u := fun t => √2/√t) (isClosed_Ici (a := (0.1:ℝ)))
    (floor_span x y) (by
      intro t ht
      have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
      exact contDiffAt_const.div (contDiffAt_id.sqrt hp.ne') (sqrt_pos.mpr hp).ne')
  have h₂ := hg.post (u := fun t => t⁻¹) (isClosed_Ici (a := (0.1:ℝ)))
    (floor_span x y) (by
      intro t ht
      have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
      exact contDiffAt_id.inv hp.ne')
  have hw := ((Good.base T (smoothV y)).positive.mul h₂).apply_smooth Fibre.mode_cont
  unfold approx Fibre.wave Fibre.pack bottom
  simpa only [div_eq_mul_inv] using h₁.mul (ha.mul hw)

theorem in_region (p : Chart T x y) (q : Plane) (hv : 0 < Vt y q)
    (hl : Vt y q < 1 - 2*width y*L x y q)
    (hr : Vt y q < 1 - 2*width y*R x y q) : q ∈ region T := by
  let w := fun i => T.frame.weight i q
  have ht : w 0 + w 1 + w 2 = 1 := by simpa only [Fin.sum_univ_three] using T.frame.total q
  have he : w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 = q := by
    have hq := T.frame.reconstruct q
    rw [Fin.sum_univ_three] at hq
    exact hq
  rw [p.right,p.left,p.apex] at he
  have h0 := congrArg (fun t : Plane => t 0) he
  have h1 := congrArg (fun t : Plane => t 1) he
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,point_zero,point_one,
    mul_zero,zero_add,add_zero,mul_one] at h0 h1
  have e : w 2 = Vt y q := (eq_div_iff p.height.ne').mpr h1
  rw [e] at h0 ht
  have hd := width_pos p.height
  have i : (2*width y*L x y q)*left x = 2*(x-q 0) := by
    unfold L
    have := lp p
    field_simp
  have j : (2*width y*R x y q)*right x = 2*(q 0-x) := by
    unfold R
    have := rp p
    field_simp
  have h₀ := mul_lt_mul_of_pos_right hl (lp p)
  have h₁ := mul_lt_mul_of_pos_right hr (rp p)
  unfold left at i h₀
  unfold right at j h₁
  apply T.frame.mem_region.mpr
  intro k
  change 0 < w k
  fin_cases k
  · change 0 < w 0; linarith only [i,h₀,h0]
  · change 0 < w 1; linarith only [j,h₁,h0,ht]
  · exact e.symm ▸ hv

end TriangleSimplicity.Gluing
