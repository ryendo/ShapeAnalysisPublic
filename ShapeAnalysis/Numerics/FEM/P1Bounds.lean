import ShapeAnalysis.Numerics.FEM.P1Pencil
import ShapeAnalysis.Certificates.SweepCertificate
import ShapeAnalysis.Numerics.FEM.TriangleFan

/-! An altitude furnishes an admissible sweep for every nondegenerate triangle. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean
namespace ShapeAnalysis
namespace Triangle

/-- Barycentric frame in the original coordinates. -/
def frame (T : Triangle) : FEM.Frame where
  vertex := T.points
  weight := T.barycentric.coord
  node i j := T.barycentric.coord_apply i j
  total x := T.barycentric.sum_coord_apply_eq_one x
  reconstruct x := by
    have h := T.barycentric.affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      (T.barycentric.sum_coord_apply_eq_one x)] at h
    exact h

@[simp] theorem frame_triangle (T : Triangle) : T.frame.triangle = T := rfl

end Triangle

namespace FEM.Frame
open Verified ShapeAnalysis.FEM.Lattice
variable (F : Frame)

theorem normal_sub (a : Fin 3) (x y : Plane) :
    inner ℝ (F.normal a) (x-y) = F.weight a x - F.weight a y := by
  rw [normal,InnerProductSpace.toDual_symm_apply]
  have e (w) : F.weight a w = F.covector a w + F.weight a 0 := congrFun (F.weight a).decomp w
  rw [map_sub,e x,e y]
  ring

theorem normal_ne (a : Fin 3) : F.normal a ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_ne a
  intro h
  have e := F.normal_sub a (F.vertex a) (F.vertex b)
  simp [h,F.node,hb.symm] at e

def altitude (a : Fin 3) := (‖F.normal a‖^2)⁻¹ • F.normal a

theorem altitude_norm (a) : ‖F.altitude a‖ = ‖F.normal a‖⁻¹ := by
  rw [altitude,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := norm_ne_zero_iff.mpr (F.normal_ne a)
  field_simp

def altitudeSweep (a : Fin 3) : Sweep F.dom where
  v := F.altitude a
  length := 1
  nonneg := zero_le_one
  exits x hx hy := by
    rw [one_smul] at hy
    have hw := F.mem_region.mp hy a
    have h := F.normal_sub a x (x - F.altitude a)
    rw [sub_sub_cancel,altitude,real_inner_smul_right,real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (F.normal_ne a)))] at h
    unfold altitude at hw
    linarith [F.weight_le_one hx a]

/-- The order of the Ritz eigenvalue is zero-based. The data grid depth
and trial grid depth may be different. -/
theorem p1_enclosure {d n : ℕ} (E : Numbering d n) (a : Fin 3) (r : ℕ)
    {D : ℝ} (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D)
    (i : Fin n) (b : Box) (hl : 0 ≤ (b.lo:ℝ))
    (hlo : Indexed.negIndex ((F.p1Pencil E).A - (b.lo:ℝ) • (F.p1Pencil E).B) ≤ i.val)
    (hup : Indexed.negIndex ((b.hi:ℝ) • (F.p1Pencil E).B - (F.p1Pencil E).A) ≤ n - 1 - i.val) :
    Triangle.eigenvalue F.triangle (ordinal i) ∈
      Icc ((b.lo:ℝ) / (1+(b.lo:ℝ)*(D^2/4^r + (‖F.normal a‖^2)⁻¹))) (b.hi:ℝ) := by
  let s := F.altitudeSweep a
  have h := s.enclosure (F.grid r) (F.p1 E) (F.grid_width hd r) (sq_nonneg _)
    (s.default_psd _ _ _) i b hl hlo hup
  have he : (D / 2^r)^2 = D^2 / 4^r := by
    rw [div_pow,← pow_mul,mul_comm r,pow_mul]; norm_num
  have hs : (s.length * ‖s.v‖)^2 = (‖F.normal a‖^2)⁻¹ := by
    simp [s,altitudeSweep,altitude_norm]
  rw [he,hs] at h
  exact h

end FEM.Frame
end ShapeAnalysis
