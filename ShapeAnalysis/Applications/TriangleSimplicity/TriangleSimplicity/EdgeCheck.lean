import TriangleSimplicity.EdgeBound
import TriangleSimplicity.EdgeRational
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open ShapeAnalysis.Verified Intval2Lean Matrix Certificates
variable {d n : ℕ}

def residual (A : Matrix (Fin n) (Fin n) ℚ) (F : LDL n) (i k : Fin n) :=
  A i k - F.entry i k

def off (A : Matrix (Fin n) (Fin n) ℚ) (F : LDL n) (i k : Fin n) : ℚ :=
  if i = k then 0 else residual A F i k

def check (A : Matrix (Fin n) (Fin n) ℚ) (F : LDL n) : Bool :=
  decide (∀ i, (∑ k, (|off A F i k| + |off A F k i|)/2) < residual A F i i)

theorem checked {A : Matrix (Fin n) (Fin n) ℚ} {F : LDL n} (ok : check A F)
    (z : Fin n → ℝ) (hz : z ≠ 0) :
    z ⬝ᵥ (factors F).mulVec z < z ⬝ᵥ (RatTriangle.realMatrix A).mulVec z := by
  apply strict_form (R := Matrix.of fun i k => (off A F i k : ℝ))
    (r := fun i => (residual A F i i : ℝ)) _ _ z hz
  · ext i k
    by_cases e : i = k <;>
      simp [RatTriangle.realMatrix,factors,off,e,residual]
  intro i
  have h := of_decide_eq_true ok i
  simp only [reserve,Matrix.of_apply]
  exact_mod_cast h

variable (T : RatTriangle) (E : Fin n → Link d)

def normalize (d : ℕ) : ℝ := (Real.sqrt (area T.frame.triangle / 4^d))⁻¹

theorem normalized (c : ℚ) (z : Fin n → ℝ) :
    z ⬝ᵥ (RatTriangle.realMatrix (matrixQ T c E)).mulVec z =
    (c:ℝ)*‖(T.frame.grid d).load ((normalize T d • D T.frame (axis 0) (axis 1) E) z)‖^2 -
      ‖(normalize T d • V T.frame (axis 0) (axis 1) E) z‖^2 := by
  have hp := area_pos T.frame.triangle
  have h := energy T.frame (axis 0) (axis 1) E c z
  rw [scale,smul_mulVec,dotProduct_smul,smul_eq_mul] at h
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,normalize,inv_pow,Real.sq_sqrt (by positivity)]
  apply mul_left_cancel₀ (show area T.frame.triangle / 4^d ≠ 0 by positivity)
  rw [h]
  field_simp

def certify {h l : ℝ} {c : ℚ} (hd : ∀ i j, ‖T.vertex i - T.vertex j‖ ≤ h)
    (hc : 0 ≤ (c:ℝ)) (hp : 0 < (h / 2^d)^2 + (c:ℝ))
    (hl : l*((h / 2^d)^2+(c:ℝ)) ≤ 1)
    (F : LDL n) (hk : F.count + (4^d-2) ≤ n)
    (ok : check (matrixQ T c E) F) : Mixed T.frame.triangle l where
  m := 4^d
  n := n
  S := T.frame.grid d
  h := h / 2^d
  c := c
  width := T.frame.grid_width hd d
  nonneg := hc
  pos := hp
  loss := hl
  flux := normalize T d • V T.frame (axis 0) (axis 1) E
  load := normalize T d • D T.frame (axis 0) (axis 1) E
  balance z w := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,real_inner_smul_left,
      real_inner_smul_left,equilibrium]
  F := F
  kernel z hD hV hz := by
    by_contra hn
    have e := checked ok z hn
    rw [normalized,hD,hV,map_zero] at e
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at e
    exact e.not_ge hz
  lower z := by
    by_cases hz : z = 0
    · simp [hz]
    exact (checked ok z hz).le.trans_eq (normalized T E c z)
  count := hk

theorem third {h l : ℝ} {c : ℚ} (hd : ∀ i j, ‖T.vertex i - T.vertex j‖ ≤ h)
    (hc : 0 ≤ (c:ℝ)) (hp : 0 < (h / 2^d)^2 + (c:ℝ))
    (hl : l*((h / 2^d)^2+(c:ℝ)) ≤ 1)
    (F : LDL n) (hk : F.count + (4^d-2) ≤ n)
    (ok : check (matrixQ T c E) F) : l ≤ eigenvalue T.frame.triangle 3 :=
  (certify T E hd hc hp hl F hk ok).sound

end TriangleSimplicity.Edge
