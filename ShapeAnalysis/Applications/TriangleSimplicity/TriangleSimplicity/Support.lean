import TriangleSimplicity.Seam
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Gluing
open Collapse
variable {T : Triangle} {x y : ℝ} {P Q : ℝ → ℝ}

structure Joined (P Q : ℝ → ℝ) : Prop where
  leftEnd : P 1 = 0
  rightEnd : Q 1 = 0
  seam : P 0 = Q 0

theorem sat_zero (n : ℕ) {t : ℝ} (h : t ≤ 0) : sat n t = 0 := by
  rw [sat,step_zero n h,step_zero n (by linarith : t-1 ≤ 0),sub_zero]

theorem sat_one (n : ℕ) {t : ℝ} (h : 1.1 ≤ t) : sat n t = 1 := by
  rw [sat,step_eq n (by linarith : 0.02 ≤ t),step_eq n (by linarith : 0.02 ≤ t-1)]
  ring

theorem amp_live (p : Chart T x y) (hj : Joined P Q) (n q)
    (h : approx x y P Q n q ≠ 0) : L x y q < 1.1 ∧ R x y q < 1.1 := by
  have ha : amplitude x y P Q n q ≠ 0 := by
    intro he
    exact h (by simp [approx,Fibre.wave,Fibre.pack,he])
  constructor
  · by_contra! hl
    have hr := (direction p q).resolve_left (by linarith)
    exact ha (by rw [amplitude,sat_one n hl,sat_zero n hr,hj.leftEnd,hj.seam]; ring)
  by_contra! hr
  have hl := (direction p q).resolve_right (by linarith)
  exact ha (by rw [amplitude,sat_zero n hl,sat_one n hr,hj.rightEnd]; ring)

theorem roof_live (p : Chart T x y) (hj : Joined P Q) (n q)
    (h : approx x y P Q n q ≠ 0) : 0.17 ≤ roof x y n q := by
  obtain ⟨hl,hr⟩ := amp_live p hj n q h
  have ha (t : ℝ) (ht : t < 1.1) : step n (2*t) ≤ 2.2 :=
    (ramp_bounds _ _).2.1.trans (max_le (by linarith) (by norm_num))
  have he : step n (2*L x y q) + step n (2*R x y q) ≤ 2.2 := by
    rcases direction p q with e|e
    · rw [step_zero n (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) e),zero_add]; exact ha _ hr
    rw [step_zero n (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) e),add_zero]; exact ha _ hl
  unfold roof
  linarith only [mul_le_mul_of_nonneg_left he (width_pos p.height).le,width_bound p.height]

theorem inside_band (p : Chart T x y) (hj : Joined P Q) (n q)
    (h : approx x y P Q n q ≠ 0) :
    1 ≤ rate (n+100)*Vt y q ∧ 1 ≤ rate (n+100)*(roof x y n q-Vt y q) := by
  constructor
  · by_contra! h0
    have e : bottom y n q = 0 := ramp_zero h0.le
    exact h (by simp [approx,Fibre.wave,Fibre.pack,e,Fibre.mode])
  by_contra! ht
  have he : step n (roof x y n q - Vt y q) = 0 := ramp_zero ht.le
  have hv : 0.14 ≤ Vt y q := by
    by_contra! hn
    have hu : 0.03 ≤ roof x y n q - Vt y q := by linarith [roof_live p hj n q h]
    nlinarith [rate_lower n]
  have hb : bottom y n q = Vt y q := step_eq n (by linarith)
  have hh : safe x y n q = Vt y q := by
    rw [safe,span,he,hb,add_zero,step_zero n (by linarith : 1/8-Vt y q ≤ 0),add_zero]
  exact h (by simp [approx,Fibre.wave,Fibre.pack,hb,hh,Fibre.mode,div_self
    (show Vt y q ≠ 0 by linarith)])

private theorem recover {a b v d : ℝ} (hd : 0 < d) (hu : d ≤ 0.375) {n : ℕ}
    (h : 1 ≤ rate (n+100)*(1-d*(step n (2*a)+step n (2*b))-v)) :
    v < 1-2*d*a := by
  have he := (le_max_left (2*a) 0).trans (ramp_bounds (n+100) (2*a)).2.2
  have hd' : 2*a ≤ step n (2*a)+step n (2*b)+2/rate (n+100) :=
    he.trans (add_le_add_left (le_add_of_nonneg_right (ramp_bounds _ _).1) _)
  have hp := rate_pos (n+100)
  rw [← sub_le_iff_le_add',le_div_iff₀ hp] at hd'
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h,hu,mul_le_mul_of_nonneg_left hd' hd.le]

theorem supported (p : Chart T x y) (hj : Joined P Q) (n : ℕ) :
    tsupport (approx x y P Q n) ⊆ region T := by
  let A := rate (n+100)
  let K := {q | 1 ≤ A*Vt y q ∧ 1 ≤ A*(roof x y n q - Vt y q)}
  have hc := (smoothV y).continuous
  have hs : IsClosed K :=
    (isClosed_le continuous_const (continuous_const.mul hc)).inter
      (isClosed_le continuous_const (continuous_const.mul
        (((good_roof T x y).smooth n).continuous.sub hc)))
  have hk : tsupport (approx x y P Q n) ⊆ K :=
    closure_minimal (fun q hq => inside_band p hj n q hq) hs
  intro q hq
  obtain ⟨h₁,h₂⟩ := hk hq
  change 1 ≤ rate (n+100)*Vt y q at h₁
  change 1 ≤ rate (n+100)*(roof x y n q-Vt y q) at h₂
  unfold roof at h₂
  have hd := width_pos p.height
  have hu := width_bound p.height
  refine in_region p q (pos_of_mul_pos_right (zero_lt_one.trans_le h₁) (rate_pos _).le)
    (recover hd hu h₂) ?_
  rw [add_comm (step _ _)] at h₂
  exact recover hd hu h₂

end TriangleSimplicity.Gluing
