import ShapeAnalysis.Certificates.TriangleRate
import ShapeAnalysis.Inverse.P1Ratios

/-! Explicit mesh errors for the two scale-free observations. -/
noncomputable section
open Set SpectralGeometry ShapeAnalysis.FEM.Lattice
namespace ShapeAnalysis

/-- Recovering the canonical coordinates preserves a supplied affine frame. -/
@[simp] theorem FEM.Frame.triangle_frame (F : FEM.Frame) : F.triangle.frame = F := by
  have he : F.triangle.frame.weight = F.weight := by
    funext i
    apply AffineMap.ext
    intro x
    have ha := F.triangle.frame.total x
    have hb := F.total x
    have h := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ F.vertex).mp
      F.independent _ _ ha hb (by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ ha,
          Finset.affineCombination_eq_linear_combination _ _ _ hb]
        exact (F.triangle.frame.reconstruct x).trans (F.reconstruct x).symm)
    exact congrFun h i
  cases F
  simp only [Triangle.frame,FEM.Frame.triangle] at he ⊢
  congr

namespace Triangle

private theorem ratio_error {p q x y a B K : ℝ} (ha : 0 < a) (hap : a ≤ p) (hp : p ≤ q)
    (hx : 0 < x) (hxb : x ≤ B) (hab : a ≤ B) (hk : 0 ≤ K) (hs : K * B < 1)
    (hi : p⁻¹ - q⁻¹ ≤ K) (he : y - x ∈ Icc 0 (K * B^2 / (1 - K * B))) :
    dist (y / q) (x / p) ≤ K * B^2 / (1 - K * B) / a := by
  have hq := (ha.trans_le hap).trans_le hp
  have hb := ha.trans_le hab
  rw [Real.dist_eq,abs_sub_le_iff]
  constructor
  · calc
      _ ≤ y / q - x / q := sub_le_sub_left (div_le_div_of_nonneg_left hx.le
        (ha.trans_le hap) hp) _
      _ = (y - x) / q := (sub_div _ _ _).symm
      _ ≤ _ := (div_le_div_of_nonneg_right he.2 hq.le).trans
        (div_le_div_of_nonneg_left (he.1.trans he.2) ha (hap.trans hp))
  · calc
      _ ≤ x / p - x / q := sub_le_sub_left (div_le_div_of_nonneg_right
        (sub_nonneg.mp he.1) hq.le) _
      _ = x * (p⁻¹ - q⁻¹) := by simp only [div_eq_mul_inv,mul_sub]
      _ ≤ x * K := mul_le_mul_of_nonneg_left hi hx.le
      _ ≤ B * K := mul_le_mul_of_nonneg_right hxb hk
      _ ≤ _ := by
        rw [le_div_iff₀ ha,le_div_iff₀ (sub_pos.mpr hs)]
        calc
          _ ≤ B * K * a * 1 := mul_le_mul_of_nonneg_left
            (sub_le_self _ (mul_nonneg hk hb.le)) (by positivity)
          _ ≤ B * K * B := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hab (by positivity)
          _ = _ := by ring

/-- Squared projection bound on the grid used by `p1Ratios d`. -/
def ratioCost (T : Triangle) (d : ℕ) (D : ℝ) := T.frame.p1Cost D / 4^(d+2)

variable (T : Triangle) (d : ℕ) {D a B : ℝ}

/-- A positive lower bound for the first level and an upper bound for the
third suffice. No simplicity or gap between these levels is needed. -/
theorem p1Ratios_error (hd : ∀ i j, ‖T.points i - T.points j‖ ≤ D)
    (ha : 0 < a) (hl : a ≤ T.eigenvalue 1) (hu : T.eigenvalue 3 ≤ B)
    (hs : T.ratioCost d D * B < 1) :
    dist (T.p1Ratios d) T.ratios ≤
      T.ratioCost d D * B^2 / (1 - T.ratioCost d D * B) / a := by
  have hab : a ≤ B := hl.trans ((SpecGeo.level_mono T.domain
    (show (1 : SpectralIndex) ≤ 3 by decide)).trans hu)
  have hk : 0 ≤ T.ratioCost d D := div_nonneg (T.frame.p1Cost_nonneg D) (by positivity)
  have h (i : Fin 3) : dist (T.p1Triple d i / T.p1Triple d 0)
      (T.eigenvalue (Verified.ordinal i) / T.eigenvalue 1) ≤
      T.ratioCost d D * B^2 / (1 - T.ratioCost d D * B) / a := by
    have h₃ := p1_three_rows d
    have hi : T.eigenvalue (Verified.ordinal i) ≤ B :=
      (SpecGeo.level_mono T.domain (show Verified.ordinal i ≤ 3 by fin_cases i <;> decide)).trans hu
    refine ratio_error ha hl ?_ (T.eigenvalue_pos _) hi hab hk hs ?_ ?_
    · exact (T.frame.p1 (enumerate (d+2))).level_le_ritz ⟨0,by omega⟩
    · exact (T.frame.p1_reciprocal_rate (enumerate_full (d+2)) hd ⟨0,by omega⟩).2
    · exact T.frame.p1_absolute_rate (enumerate_full (d+2)) hd ⟨i.val,by omega⟩ hi hs
  rw [Prod.dist_eq]
  exact max_le (h 1) (h 2)

/-- At a single depth, a distance larger than both error radii combined
certifies distinct continuous ratio data. -/
theorem ratios_ne_of_p1_gap {U : Triangle} {r s : ℝ}
    (ht : dist (T.p1Ratios d) T.ratios ≤ r) (hu : dist (U.p1Ratios d) U.ratios ≤ s)
    (hgap : r + s < dist (T.p1Ratios d) (U.p1Ratios d)) : T.ratios ≠ U.ratios := by
  intro he
  rw [he] at ht
  rw [dist_comm] at hu
  exact hgap.not_ge ((dist_triangle _ U.ratios _).trans (add_le_add ht hu))

/-- A uniform mesh error yields recovery on any candidate set with a
known separation margin, at the specified depth and noise level. -/
theorem noisy_recovery_at {S : Set Triangle} (ht : T ∈ S) {ρ γ δ ε : ℝ}
    (hr : ∀ U ∈ S, dist (U.p1Ratios d) U.ratios ≤ ρ)
    (hsep : ∀ U ∈ S, ¬congruence.r T U → γ ≤ dist U.ratios T.ratios)
    (hgap : 2 * (ρ + δ) + ε < γ) {b : ℝ × ℝ} (hn : dist b T.ratios ≤ δ)
    {U : Triangle} (hu : U ∈ S)
    (hfit : ∀ V ∈ S, dist (U.p1Ratios d) b ≤ dist (V.p1Ratios d) b + ε) :
    congruence.r T U := by
  by_contra h
  have h₁ := dist_triangle U.ratios (U.p1Ratios d) T.ratios
  have h₂ := dist_triangle (U.p1Ratios d) b T.ratios
  have h₃ := dist_triangle (T.p1Ratios d) T.ratios b
  rw [dist_comm U.ratios (U.p1Ratios d)] at h₁
  rw [dist_comm T.ratios b] at h₃
  linarith only [h₁,h₂,h₃,hr T ht,hr U hu,hfit T ht,hn,hgap,hsep U hu h]

end Triangle
namespace FEM.RatTriangle

/-- Exact rational radius for the maximum of the two ratio errors. The
argument d counts subdivisions after the first two. -/
def ratioRadius (T : RatTriangle) (d : ℕ) (D a B : ℚ) :=
  let K := T.rateCost (d+2) D 1
  K * B^2 / (1 - K * B) / a

theorem ratios_error (T : RatTriangle) (d : ℕ) {D a B : ℚ}
    (hd : ∀ i j, T.lengthSq i j ≤ D) (ha : 0 < a)
    (hl : (a : ℝ) ≤ Triangle.eigenvalue T.frame.triangle 1)
    (hu : Triangle.eigenvalue T.frame.triangle 3 ≤ (B : ℝ))
    (hs : T.rateCost (d+2) D 1 * B < 1) :
    dist (Triangle.p1Ratios T.frame.triangle d) (Triangle.ratios T.frame.triangle) ≤
      (T.ratioRadius d D a B : ℝ) := by
  have hD : 0 ≤ D := le_trans (by simp [lengthSq]) (hd 0 0)
  have he : (T.rateCost (d+2) D 1 : ℝ) = Triangle.ratioCost T.frame.triangle d (Real.sqrt D) := by
    rw [T.rateCost_eq _ hD, Rat.cast_one, mul_one, Triangle.ratioCost,Frame.triangle_frame]
  have ht : (T.rateCost (d+2) D 1 : ℝ) * B < 1 := by exact_mod_cast hs
  rw [he] at ht
  unfold ratioRadius
  dsimp only
  push_cast
  rw [he]
  exact Triangle.p1Ratios_error _ _ (T.diameter hd) (by exact_mod_cast ha) hl hu ht

end FEM.RatTriangle
end ShapeAnalysis
