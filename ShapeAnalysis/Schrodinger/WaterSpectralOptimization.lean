import ShapeAnalysis.Schrodinger.WaterSpectrum

/-! Optimize the full resolvent spectrum over all nuclear shapes.
No attainment, dissociation threshold or simplicity assumption enters
the least-upper-bound statement. -/
noncomputable section
open Set
namespace ShapeAnalysis.Schrodinger.Water

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] (P : ∀ x : shapes, Realization x.val E)
  (h : ∀ x, ∃ s : ℝ, IsCoercive ((P x).a + s • (P x).m))

def operator345 (x : shapes) : E →L[ℝ] E :=
  (P x).resolvent (s := 345) (by
    obtain ⟨s,hs⟩ := h x
    exact (P x).shift345 x.property hs)

theorem operator345_top (x : shapes) :
    IsGreatest (spectrum ℝ (operator345 P h x)) (value x.val + 345)⁻¹ :=
  (P x).resolvent_top x.property _

private theorem shift_lower : 0 < optimum + 345 := by
  linarith only [screened_optimum.1]

/-- Exact spectral optimization even in the event of escape to infinity. -/
theorem spectral_supremum :
    IsLUB {t : ℝ | ∃ x : shapes, t ∈ spectrum ℝ (operator345 P h x)} (optimum+345)⁻¹ := by
  constructor
  · rintro t ⟨x,ht⟩
    exact ((operator345_top P h x).2 ht).trans
      (inv_anti₀ shift_lower (by linarith only [optimum_le x.property]))
  · intro b hb
    have hle (x : shapes) : (value x.val + 345)⁻¹ ≤ b :=
      hb ⟨x,(operator345_top P h x).1⟩
    have hx (x : shapes) : 0 < value x.val + 345 := by
      linarith only [shift_lower,optimum_le x.property]
    obtain ⟨z,hz,_⟩ := bounded_minimum (B := 1) one_pos
    let z' : shapes := ⟨z,hz.1⟩
    have hp := (inv_pos.mpr (hx z')).trans_le (hle z')
    rw [← inv_le_inv₀ hp (inv_pos.mpr shift_lower),inv_inv,← sub_le_iff_le_add]
    apply optimum_spec.1.2
    rintro _ ⟨x,hx',rfl⟩
    rw [sub_le_iff_le_add]
    simpa using (inv_le_inv₀ hp (inv_pos.mpr (hx ⟨x,hx'⟩))).mpr (hle ⟨x,hx'⟩)

theorem spectral_maximizer (x : shapes) :
    (optimum+345)⁻¹ ∈ spectrum ℝ (operator345 P h x) ↔
      IsMinOn value shapes x.val := by
  rw [optimal_iff x.property]
  constructor
  · intro ht
    have he := (operator345_top P h x).2 ht
    have hx : 0 < value x.val + 345 := by linarith only [shift_lower,optimum_le x.property]
    exact le_antisymm (by linarith only [(inv_le_inv₀ shift_lower hx).mp he]) (optimum_le x.property)
  · intro he
    rw [← he]
    exact (operator345_top P h x).1

/-- Uniform exclusion for every real spectral point, including eigenvalues. -/
theorem spectral_angle_gap (x : shapes) (hr : x.val 0 ≤ 2) (hs : x.val 1 ≤ 2)
    (he : |x.val 0 - x.val 1| ≤ 9/1000) (ha : bondAngle x.val ≤ 1/2) :
    ∀ t ∈ spectrum ℝ (operator345 P h x), t < (optimum+1/30+345)⁻¹ := by
  have hg := small_angle_gap x.property hr hs he ha
  have hp : 0 < optimum + 1/30 + 345 := by linarith only [shift_lower]
  have hx : 0 < value x.val + 345 := by linarith only [hp,hg]
  intro t ht
  exact ((operator345_top P h x).2 ht).trans_lt
    ((inv_lt_inv₀ hx hp).mpr (by linarith only [hg]))

end ShapeAnalysis.Schrodinger.Water
