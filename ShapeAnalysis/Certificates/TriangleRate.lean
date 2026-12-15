import ShapeAnalysis.Analysis.TriangleRegularity

/-! Quantitative projection and eigenvalue errors on full dyadic meshes. -/
open Set SpectralGeometry Intval2Lean
open ShapeAnalysis.FEM.Lattice ShapeAnalysis.Verified
namespace ShapeAnalysis.FEM
namespace Frame
variable (F : Frame) {d n : ℕ} {E : Numbering d n} {D : ℝ}

theorem p1_projection_rate (hE : E.Full) (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D) :
    (F.p1 E).ErrorBound (Real.sqrt (F.p1Cost D / 4^d)) := by
  simpa only [mul_one] using F.p1_error_of_dense hE hd zero_le_one F.regularLoads_dense

theorem p1_inverse_rate (hE : E.Full) (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D) :
    ‖Conforming.inverseDirichlet F.dom - (F.p1 E).discreteInverse‖ ≤ F.p1Cost D / 4^d := by
  have h := ((F.p1 E).error_iff_opNorm (Real.sqrt_nonneg _)).mp (F.p1_projection_rate hE hd)
  rwa [Real.sq_sqrt (div_nonneg (F.p1Cost_nonneg D) (by positivity))] at h

theorem p1_reciprocal_rate (hE : E.Full) (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D)
    (i : Fin n) :
    (SpecGeo.level F.dom (ordinal i))⁻¹ - ((F.p1Pencil E).values i)⁻¹ ∈
      Icc 0 (F.p1Cost D / 4^d) := by
  simpa only [mul_one] using F.reciprocal_rate hE hd zero_le_one F.regularLoads_dense i

/-- An upper bound for the continuous eigenvalue gives a mesh threshold
and an absolute error bound without evaluating a discrete eigenvalue. -/
theorem p1_absolute_rate (hE : E.Full) (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D)
    (i : Fin n) {B : ℝ} (hb : SpecGeo.level F.dom (ordinal i) ≤ B)
    (hs : F.p1Cost D / 4^d * B < 1) :
    (F.p1Pencil E).values i - SpecGeo.level F.dom (ordinal i) ∈
      Icc 0 (F.p1Cost D / 4^d * B^2 / (1 - F.p1Cost D / 4^d * B)) := by
  refine ⟨sub_nonneg.mpr ((F.p1 E).level_le_ritz i), ?_⟩
  let a := SpecGeo.level F.dom (ordinal i)
  let b := (F.p1Pencil E).values i
  let K := F.p1Cost D / 4^d
  have ha : 0 < a := SpecGeo.level_pos _ _
  have hp : 0 < b := (F.p1 E).ritz_pos i
  have hk : 0 ≤ K := div_nonneg (F.p1Cost_nonneg D) (by positivity)
  have ht : a⁻¹ - b⁻¹ ≤ K := (F.p1_reciprocal_rate hE hd i).2
  have h : b - a ≤ K * a * b := by
    field_simp at ht
    nlinarith only [ht]
  have hu : b - a ≤ K * B * b :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk) hp.le)
  change b - a ≤ K * B^2 / (1 - K * B)
  rw [le_div_iff₀ (sub_pos.mpr hs)]
  have hv : K * B * a ≤ K * B * B := mul_le_mul_of_nonneg_left hb
    (mul_nonneg hk (ha.le.trans hb))
  nlinarith only [hu,hv]

end Frame

namespace RatTriangle
variable (T : RatTriangle) {d n : ℕ} {E : Numbering d n}

/-- D bounds the squared edge lengths. -/
def rateLower (d : ℕ) (D l : ℚ) := l / (1 + l * T.rateCost d D 1)

theorem inverse_rate (hE : E.Full) {D : ℚ} (hd : ∀ i j, T.lengthSq i j ≤ D) :
    ‖Conforming.inverseDirichlet T.frame.dom - (T.frame.p1 E).discreteInverse‖ ≤
      (T.rateCost d D 1 : ℝ) := by
  have hD : 0 ≤ D := le_trans (by simp [lengthSq]) (hd 0 0)
  rw [T.rateCost_eq d hD, Rat.cast_one, mul_one]
  exact T.frame.p1_inverse_rate hE (T.diameter hd)

/-- A rational accuracy test using any certified upper bound on the
continuous level, including one obtained by affine comparison. -/
theorem absolute_rate (hE : E.Full) {D B : ℚ} (hd : ∀ i j, T.lengthSq i j ≤ D)
    (i : Fin n) (hb : Triangle.eigenvalue T.frame.triangle (ordinal i) ≤ (B : ℝ))
    (hs : T.rateCost d D 1 * B < 1) :
    (T.frame.p1Pencil E).values i - Triangle.eigenvalue T.frame.triangle (ordinal i) ∈
      Icc 0 ((T.rateCost d D 1 * B^2 / (1 - T.rateCost d D 1 * B) : ℚ) : ℝ) := by
  have hD : 0 ≤ D := le_trans (by simp [lengthSq]) (hd 0 0)
  have ht : (T.rateCost d D 1 : ℝ) * B < 1 := by exact_mod_cast hs
  have he := T.rateCost_eq d hD 1
  rw [Rat.cast_one, mul_one] at he
  rw [he] at ht
  push_cast
  rw [he]
  exact T.frame.p1_absolute_rate hE (T.diameter hd) i hb ht

theorem certified_rate (hE : E.Full) {D : ℚ}
    (hd : ∀ i j, T.lengthSq i j ≤ D) (i : Fin n) (b : Box) (hl : 0 ≤ b.lo)
    (hb : Indexed.RankedEigenvalue (T.frame.p1Pencil E).A (T.frame.p1Pencil E).B i b) :
    Triangle.eigenvalue T.frame.triangle (ordinal i) ∈
      Icc ((T.rateLower d D b.lo : ℚ) : ℝ) (b.hi : ℝ) := by
  exact T.rate_enclosure hE hd (zero_le_one : (0:ℚ) ≤ 1)
    (by simpa using T.frame.regularLoads_dense) i b hl hb

end RatTriangle
end ShapeAnalysis.FEM
