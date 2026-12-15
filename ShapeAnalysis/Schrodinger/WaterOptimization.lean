import ShapeAnalysis.Schrodinger.WaterProfile

/-! A two-parameter shape optimization for the full ten-electron
variational problem. The second OH bond is the longer one and is set
to unit length. The first length is a ratio, with no symmetry constraint. -/

noncomputable section
open Set ShapeAnalysis.Schrodinger.Dilation
namespace ShapeAnalysis.Schrodinger.Water

def sectionShapes := {q ∈ shapes | q 0 ≤ 1 ∧ q 1 = 1}
def optimum := sInf (value '' shapes)

variable {x q : Space} {u : Wave 10} {r : ℝ}

theorem normalize_shape (hx : x ∈ shapes) :
    ∃ q ∈ sectionShapes, ∃ r > 0, value (scale r q) = value x ∧
      q 2 = bondAngle x ∧ r = max (x 0) (x 1) := by
  obtain ⟨y,hy,ho,he,ha,hb,_⟩ := order_geometry hx
  have hr := hy.2.1
  let q := scale (y 1)⁻¹ y
  have hq : q ∈ sectionShapes := by
    refine ⟨scale_valid (inv_pos.mpr hr) hy,?_,inv_mul_cancel₀ hr.ne'⟩
    change (y 1)⁻¹ * y 0 ≤ 1
    rw [inv_mul_le_iff₀ hr,mul_one]
    exact ho
  refine ⟨q,hq,y 1,hr,?_,?_,?_⟩
  · unfold q
    rw [scale_scale,mul_inv_cancel₀ hr.ne',scale_one,he]
  · rw [bondAngle_eq hx]
    exact ha
  · rwa [max_eq_right ho] at hb

theorem optimum_spec : IsGLB (value '' shapes) optimum ∧ optimum ∈ Icc (-500) 0 := by
  let x : Space := !₂[1,1,180]
  have hx : x ∈ shapes := by
    change (0:ℝ) < 1 ∧ (0:ℝ) < 1 ∧ (180:ℝ) ∈ Icc 0 180 ∧ ((180:ℝ) = 0 → (1:ℝ) ≠ 1)
    norm_num
  have hb : (-500:ℝ) ∈ lowerBounds (value '' shapes) := by
    rintro _ ⟨y,hy,rfl⟩
    exact lower hy
  have he : IsGLB (value '' shapes) optimum := isGLB_csInf ⟨_,x,hx,rfl⟩ ⟨_,hb⟩
  have hl : optimum ≤ -strength x :=
    (ray_infimum hx).2 (by rintro _ ⟨r,hr,rfl⟩; exact he.1 ⟨_,scale_valid hr hx,rfl⟩)
  exact ⟨he,he.2 hb,hl.trans (neg_nonpos.mpr (strength_spec hx).2.1)⟩

theorem optimum_le (hx : x ∈ shapes) : optimum ≤ value x :=
  optimum_spec.1.1 ⟨_,hx,rfl⟩

theorem optimal_iff (hx : x ∈ shapes) : IsMinOn value shapes x ↔ value x = optimum := by
  constructor
  · intro h
    exact le_antisymm (optimum_spec.1.2 (by rintro _ ⟨y,hy,rfl⟩; exact h hy)) (optimum_le hx)
  · intro h y hy
    exact h.trans_le (optimum_le hy)

theorem strength_bound (hx : x ∈ shapes) : strength x ≤ -optimum := by
  have hb : optimum ≤ -strength x := (ray_infimum hx).2 (by
    rintro _ ⟨r,hr,rfl⟩
    exact optimum_le (scale_valid hr hx))
  linarith

theorem gain_bound (hx : x ∈ shapes) (hu : Trial spin u) : gain x u ≤ -optimum :=
  ((strength_spec hx).1.1 ⟨_,hu,rfl⟩).trans (strength_bound hx)

theorem ray_bound (hx : x ∈ shapes) (hr : 0 < r) : -strength x ≤ value (scale r x) :=
  (ray_infimum hx).1 ⟨r,hr,rfl⟩

/-- Equality of optimal values on the unbounded three-coordinate nuclear
domain and on the two-coordinate section with the scale eliminated. -/
theorem shape_optimization : IsLUB (strength '' sectionShapes) (-optimum) := by
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    exact strength_bound hq.1
  · intro b hb
    have he : -b ≤ optimum := by
      apply optimum_spec.1.2
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨q,hq,r,hr,he,_⟩ := normalize_shape hx
      rw [← he]
      exact (neg_le_neg (hb ⟨q,hq,rfl⟩)).trans (ray_bound hq.1 hr)
    linarith

theorem optimizer_profile (hx : x ∈ shapes) (hm : IsMinOn value shapes x) :
    ∃ q ∈ sectionShapes, q 2 = bondAngle x ∧ strength q = -optimum ∧
      IsMaxOn strength sectionShapes q := by
  obtain ⟨q,hq,r,hr,he,ha,_⟩ := normalize_shape hx
  have hi := ray_bound hq.1 hr
  have hv := (optimal_iff hx).mp hm
  have hg : strength q = -optimum := le_antisymm (strength_bound hq.1) (by linarith)
  exact ⟨q,hq,ha,hg,fun y hy => (strength_bound hy.1).trans_eq hg.symm⟩

/-- Quantitative molecular virial estimate for *any* approximate joint
minimizer. It includes states that do not attain the electronic infimum. -/
theorem virial_error (hx : x ∈ shapes) (hu : Trial spin u) :
    (Real.sqrt (T u) - Real.sqrt (-optimum))^2 ≤ energy (system x) u - optimum := by
  have ht := T_pos hu
  have he := neg_nonneg.mpr optimum_spec.2.2
  have hb := ((strength_le hx).mp (strength_bound hx)) u hu
  have hs : -W x u ≤ 2 * Real.sqrt (T u) * Real.sqrt (-optimum) := by
    apply le_trans (le_max_right 0 (-W x u))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt he]
    linarith
  unfold W at hs
  linarith only [hs,Real.sq_sqrt ht.le,Real.sq_sqrt he]

theorem virial (hx : x ∈ shapes) (hm : IsMinOn value shapes x)
    (hu : Trial spin u) (hu' : energy (system x) u = value x) :
    T u = -value x ∧ 2*T u + W x u = 0 := by
  have he := (optimal_iff hx).mp hm
  have hs := virial_error hx hu
  have hh : Real.sqrt (T u) = Real.sqrt (-optimum) := by
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have ht := congrArg (fun t : ℝ => t^2) hh
  rw [Real.sq_sqrt (T_nonneg u),Real.sq_sqrt (neg_nonneg.mpr optimum_spec.2.2)] at ht
  unfold W
  constructor <;> linarith

end ShapeAnalysis.Schrodinger.Water
