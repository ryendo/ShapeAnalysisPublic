import ShapeAnalysis.Numerics.FEM.ReferenceMode
import ShapeAnalysis.Numerics.FEM.QuarticBounds
import ShapeAnalysis.Optimization.RightMinimum

/-! Transport of indexed bounds and fixed-area localization on right triangles. -/
noncomputable section
open Set Real SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM.RightTriangles

theorem indexed (i : Fin 3) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    EnclosesOn (cell a b) (fun s => Triangle.eigenvalue (shape s) (Verified.ordinal i))
      ((5*π^2/9)/b^2) (((Reference.Quartic.boxes i).hi : ℝ)/a^2) := by
  refine transport ⟨?_, Reference.Quartic.upper i⟩ ha hab
  rw [← Reference.Sine.exact_first]
  exact SpecGeo.level_mono Reference.domain (show 1 ≤ Verified.ordinal i from Nat.succ_le_succ (Nat.zero_le _))

theorem unit_first : first unit = 5*π^2/9 := by
  have h := transport (k := 1) (l := 5*π^2/9) (u := 5*π^2/9)
    ⟨Reference.Sine.exact_first.ge, Reference.Sine.exact_first.le⟩
    (a := 1) (b := 1) zero_lt_one le_rfl (x := unit) (by simp [cell,unit])
  simpa only [first, one_pow, div_one] using le_antisymm h.2 h.1

/-- Even the largest of the first three observations in the large cell is
separated from the first observation in the small cell. -/
theorem cross_gap {s t : Scales} (hs : s ∈ cell 1 (6/5)) (ht : t ∈ cell (9/4) 3) :
    Triangle.eigenvalue (shape t) 3 + 1/5 ≤ first s := by
  have hlo := (transport Reference.Sine.interval (by norm_num) (by norm_num) hs).1
  have hr : Triangle.eigenvalue Reference.frame.triangle 3 ∈ Icc 0 (18110101/1000000) :=
    ⟨(Triangle.eigenvalue_pos _ _).le, Reference.Quartic.third⟩
  have hhi := (transport hr (by norm_num) (by norm_num) ht).2
  unfold first
  linarith only [hlo,hhi]

def freq (s : Scales) (i : Fin 2) := π / (3*(s i).val)
def angle (s : Scales) (i : Fin 2) (x : Plane) := freq s i * ((s i).val + x i)

private theorem sine_pos (s : Scales) (i : Fin 2) (x) (hx : x ∈ Triangle.region (shape s)) :
    0 < sin (angle s i x) := by
  obtain ⟨ha,hb⟩ := width s x hx i
  have hp := scale_pos s i
  apply sin_pos_of_pos_of_lt_pi
  · exact mul_pos (div_pos pi_pos (by positivity)) (by linarith)
  rw [angle, freq, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) pi_pos

def sineFlux (s : Scales) (i : Fin 2) : Flux (Triangle.domain (shape s)) (axis i) where
  field x := freq s i * cos (angle s i x) * (sin (angle s i x))⁻¹
  diff x := -(freq s i)^2 - (freq s i * cos (angle s i x) * (sin (angle s i x))⁻¹)^2
  smooth x hx := by
    have h : ContDiff ℝ ∞ (angle s i) := contDiff_const.mul
      (contDiff_const.add (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff)
    exact (contDiffAt_const.mul (contDiff_cos.comp h).contDiffAt).mul
      ((contDiff_sin.comp h).contDiffAt.inv (sine_pos s i x hx).ne')
  direction x hx := by
    let p : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    have h : HasFDerivAt (angle s i) (freq s i • p) x :=
      (p.hasFDerivAt.const_add _).const_mul _
    have hd := (h.cos.const_mul (freq s i)).mul
      ((hasDerivAt_inv (sine_pos s i x hx).ne').comp_hasFDerivAt x h.sin)
    rw [show fderiv ℝ (fun y => freq s i * cos (angle s i y) * (sin (angle s i y))⁻¹) x = _
      from hd.fderiv]
    simp [p,axis]
    have hp := sine_pos s i x hx
    field_simp
    ring

theorem sine_lower (s : Scales) : freq s 0 ^ 2 + freq s 1 ^ 2 ≤ first s := by
  obtain ⟨u,hu,_⟩ := SpecGeo.exists_oriented (Triangle.domain (shape s)) 0
  have h := lower_of_flux (sineFlux s 0) (sineFlux s 1) Reference.norm_proj
    (l := freq s 0 ^ 2 + freq s 1 ^ 2) (fun x _ => by simp only [sineFlux]; exact le_of_eq (by ring)) u
  rw [hu.unit, one_pow, mul_one, hu.energy] at h
  exact h

/-- An observation no larger than the reference forces the aspect ratio
into a compact interval. This applies in particular to every minimizer. -/
theorem fixed_sum {s : Scales} (hs : s ∈ fixed) (h : first s ≤ first unit) :
    (s 0).val^2 + (s 1).val^2 ≤ 5 := by
  have hl := (sine_lower s).trans (h.trans_eq unit_first)
  change (s 0).val * (s 1).val = 1 at hs
  have e (i j) (he : (s i).val * (s j).val = 1) : freq s i = (π/3) * (s j).val := by
    have hp := scale_pos s i
    unfold freq
    field_simp
    linarith
  rw [e 0 1 hs, e 1 0 ((mul_comm _ _).trans hs)] at hl
  apply le_of_mul_le_mul_left _ (show 0 < π^2 by positivity)
  linarith

private theorem squared_scale {x y : ℝ} (h : x*y = 1) (hb : x^2+y^2 ≤ 5) :
    x^2 ∈ Icc ((5-√21)/2) ((5+√21)/2) := by
  have he : (2*x^2-5)^2 ≤ (√21)^2 := by
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg x), congrArg (fun u : ℝ => u^2) h]
  have ha := abs_le.mp (le_of_sq_le_sq (by simpa using he) (Real.sqrt_nonneg 21) :
    |2*x^2-5| ≤ √21)
  exact ⟨by linarith [ha.1],by linarith [ha.2]⟩

theorem minimizer_scales {s : Scales} (hs : s ∈ fixed) (hm : IsMinOn first fixed s) (i) :
    (s i).val^2 ∈ Icc ((5-√21)/2) ((5+√21)/2) := by
  have h := fixed_sum hs (isMinOn_iff.mp hm unit unit_fixed)
  change (s 0).val * (s 1).val = 1 at hs
  fin_cases i
  · exact squared_scale hs h
  · exact squared_scale ((mul_comm _ _).trans hs) ((add_comm _ _).trans_le h)

end ShapeAnalysis.FEM.RightTriangles
