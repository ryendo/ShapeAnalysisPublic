import ShapeAnalysis.Applications.RightTriangles.RightTriangles

/-! Bounds at fixed area for right triangles. The two independent scale
parameters are related by their product only after the spectral estimates. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.RightTriangles

def factor (s : Scales) := (s 0).val * (s 1).val

theorem det (s : Scales) :
    LinearMap.det (stretch s).toAffineEquiv.linear.toLinearMap = factor s := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let f := (stretch s).toAffineEquiv.linear.toLinearMap
  have h : LinearMap.toMatrix b b f = Matrix.diagonal (fun i => (s i).val) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rw [show b j = EuclideanSpace.single j (1 : ℝ) from EuclideanSpace.basisFun_apply _ _ _]
    change (s i).val * ((EuclideanSpace.single j (1:ℝ) : Plane) i) = _
    by_cases he : i = j
    · subst j; simp
    · simp [he]
  rw [← LinearMap.det_toMatrix b, h, Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

theorem area (s : Scales) : Triangle.area (shape s) = factor s * (9/2) := by
  have hp : 0 < factor s := mul_pos (s 0).property (s 1).property
  rw [Triangle.area, shape, Triangle.region_transform, measureReal_def]
  change (volume ((stretch s).toAffineEquiv.linear.toLinearMap ''
    Triangle.region Reference.frame.triangle)).toReal = _
  rw [Measure.addHaar_image_linearMap, det, abs_of_pos hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le, ← Reference.area]
  rfl

def fixed := {s : Scales | factor s = 1}

theorem fixed_iff (s : Scales) : s ∈ fixed ↔ Triangle.area (shape s) = 9/2 := by
  rw [area]
  change factor s = 1 ↔ _
  constructor <;> intro h <;> linarith

theorem width (s : Scales) (x : Plane) (hx : x ∈ Triangle.region (shape s)) (i : Fin 2) :
    -(s i).val < x i ∧ x i < 2*(s i).val := by
  obtain ⟨h₀,h₁,h₂⟩ := (mem_region s x).mp hx
  have h : -1 < x i / (s i).val ∧ x i / (s i).val < 2 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> constructor <;> linarith
  have hp : 0 < (s i).val := (s i).property
  exact ⟨by simpa using (lt_div_iff₀ hp).mp h.1, (div_lt_iff₀ hp).mp h.2⟩

def stripFlux (s : Scales) (i : Fin 2) : Flux (Triangle.domain (shape s)) (axis i) where
  field x := ((s i).val + x i)⁻¹ - (2*(s i).val - x i)⁻¹
  diff x := -(((s i).val + x i)^2)⁻¹ - ((2*(s i).val - x i)^2)⁻¹
  smooth x hx := by
    obtain ⟨ha,hb⟩ := width s x hx i
    have hp := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff (n := ∞)
    have hl : ContDiff ℝ ∞ (fun y : Plane => (s i).val + y i) := contDiff_const.add hp
    have hr : ContDiff ℝ ∞ (fun y : Plane => 2*(s i).val - y i) := contDiff_const.sub hp
    exact (hl.contDiffAt.inv (by dsimp; linarith)).sub (hr.contDiffAt.inv (by dsimp; linarith))
  direction x hx := by
    obtain ⟨ha,hb⟩ := width s x hx i
    let p : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    have hl : HasFDerivAt (fun y : Plane => (s i).val + y i) p x :=
      p.hasFDerivAt.const_add _
    have hr : HasFDerivAt (fun y : Plane => 2*(s i).val - y i) (-p) x :=
      p.hasFDerivAt.const_sub _
    have hd := ((hasDerivAt_inv (show (s i).val + x i ≠ 0 by linarith)).comp_hasFDerivAt x hl).sub
      ((hasDerivAt_inv (show 2*(s i).val - x i ≠ 0 by linarith)).comp_hasFDerivAt x hr)
    rw [show fderiv ℝ (fun y : Plane => ((s i).val + y i)⁻¹ - (2*(s i).val - y i)⁻¹) x =
      _ from hd.fderiv]
    simp [p, axis]

def strip (c : ℝ) : ℝ := 8/(9*c^2)

private theorem strip_algebra {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b=3*c) :
    strip c ≤ -(-(a^2)⁻¹ - (b^2)⁻¹) - (a⁻¹ - b⁻¹)^2 := by
  calc
    strip c ≤ 2/(a*b) := by
      unfold strip
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a-b), congrArg (fun y : ℝ => y^2) h]
    _ = _ := by field_simp; ring

theorem strip_lower (s : Scales) : strip (s 0).val + strip (s 1).val ≤ first s := by
  obtain ⟨u, hu, _⟩ := SpecGeo.exists_oriented (Triangle.domain (shape s)) 0
  have hb (i : Fin 2) (x : Plane) (hx : x ∈ Triangle.region (shape s)) :
      strip (s i).val ≤ -(stripFlux s i).diff x - ((stripFlux s i).field x)^2 := by
    obtain ⟨ha,hc⟩ := width s x hx i
    exact strip_algebra (a := (s i).val + x i) (b := 2*(s i).val - x i)
      (by linarith) (by linarith) (s i).property (by ring)
  have h := lower_of_flux (stripFlux s 0) (stripFlux s 1) Reference.norm_proj
    (fun x hx => add_le_add (hb 0 x hx) (hb 1 x hx)) u
  rw [hu.unit, one_pow, mul_one, hu.energy] at h
  exact h

def unit : Scales := fun _ => ⟨1,by norm_num⟩

theorem unit_fixed : unit ∈ fixed := by norm_num [fixed, factor, unit]

theorem unit_upper : first unit ≤ 8 := by
  have h : unit ∈ cell 1 1 := by simp [cell, unit]
  simpa using (bounds zero_lt_one le_rfl h).2

private theorem strip_pos (s : Scales) (i : Fin 2) : 0 < strip (s i).val := by
  have hp : 0 < (s i).val := (s i).property
  unfold strip
  positivity

theorem short_side (s : Scales) {i : Fin 2} (hi : (s i).val ≤ 1/3) : 8 < first s := by
  have hp : 0 < (s i).val := (s i).property
  have hb : 8 ≤ strip (s i).val := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [pow_le_pow_left₀ hp.le hi 2]
  refine lt_of_lt_of_le ?_ (strip_lower s)
  fin_cases i
  · exact hb.trans_lt (lt_add_of_pos_right _ (strip_pos s 1))
  · exact hb.trans_lt (lt_add_of_pos_left _ (strip_pos s 0))

theorem localize_of_le {s : Scales} (hs : s ∈ fixed) (ht : first s ≤ 8) :
    ∀ i, (s i).val ∈ Ioo (1/3:ℝ) 3 := by
  have lo (i) : 1/3 < (s i).val := lt_of_not_ge (fun h => (short_side s h).not_ge ht)
  change (s 0).val * (s 1).val = 1 at hs
  intro i
  refine ⟨lo i, ?_⟩
  fin_cases i
  · change (s 0).val < 3
    nlinarith [lo 0, lo 1]
  · change (s 1).val < 3
    nlinarith [lo 0, lo 1]

/-- Any global minimizer at the prescribed area lies strictly inside this box.
No existence or uniqueness of a minimizer is assumed elsewhere. -/
theorem localize {s : Scales} (hs : s ∈ fixed) (hm : IsMinOn first fixed s) :
    ∀ i, (s i).val ∈ Ioo (1/3:ℝ) 3 := by
  exact localize_of_le hs ((isMinOn_iff.mp hm unit unit_fixed).trans unit_upper)

/-- At the same area as the reference triangle a short leg separates
the observation from that of the isosceles member. -/
theorem separate_fixed {s : Scales} (hs : s ∈ fixed) {i : Fin 2}
    (hi : (s i).val ≤ 1/3) :
    Triangle.area (shape s) = Triangle.area (shape unit) ∧ first unit < first s :=
  ⟨((fixed_iff s).mp hs).trans ((fixed_iff unit).mp unit_fixed).symm,
    unit_upper.trans_lt (short_side s hi)⟩

end ShapeAnalysis.FEM.RightTriangles
