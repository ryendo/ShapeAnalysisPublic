import ShapeAnalysis.Numerics.FEM.SweepBound
import ShapeAnalysis.Certificates.FluxCorrection

/-! Certified default constants for both original and corrected reconstructions. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Matrix Intval2Lean
namespace ShapeAnalysis.FEM
open Verified
variable {Ω : EuclideanDomain 2} {n m : ℕ} {P : Pencil n}

namespace Sweep
variable (s : Sweep Ω) (S : Cells Ω m) (V : Conforming Ω P) {h : ℝ} (hd : S.Width h)

theorem defect_le (z) :
    ‖(s.reconstruct S V hd).defect z‖^2 ≤ (s.length * ‖s.v‖)^2 * ‖S.load z‖^2 := by
  let σ := s.flux S z
  let a := gradZero Ω (V.embed (V.solve σ))
  have ho : inner ℝ a (σ - a) = 0 := V.solve_orthogonal σ (V.solve σ)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at ho
  change ‖σ - a‖^2 ≤ _
  apply le_trans _ (s.flux_bound S z)
  rw [norm_sub_sq_real,real_inner_comm,ho]
  linarith only [sq_nonneg ‖a‖]

theorem defect_psd {K : ℝ} (R : V.Reconstruction m (h^2))
    (hb : ∀ z, ‖R.defect z‖^2 ≤ K * ‖S.load z‖^2) :
    (K • S.mass - R.gram).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (S.mass_pos.isHermitian.smul (show IsSelfAdjoint K from star_trivial _)).sub
      (Matrix.isHermitian_gram _ _)
  intro z
  rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg,← S.load_mass,← R.gram_eq]
  exact hb z

theorem default_psd :
    ((s.length * ‖s.v‖)^2 • S.mass - (s.reconstruct S V hd).gram).PosSemidef :=
  defect_psd S V _ (s.defect_le S V hd)

theorem corrected_psd (t : Sweep Ω) :
    ((s.length * ‖s.v‖)^2 • S.mass -
      ((s.reconstruct S V hd).improve _ (s.difference t S)).gram).PosSemidef :=
  defect_psd S V _ fun z =>
    ((s.reconstruct S V hd).no_worse _ (s.difference t S) z).trans (s.defect_le S V hd z)

end Sweep

namespace Reference

theorem corrected_psd {P : Pencil n} (V : Conforming domain P) (d : ℕ) :
    ((9:ℝ) • (frame.grid d).mass - (corrected V d).gram).PosSemidef := by
  have e : (horizontal.length * ‖horizontal.v‖)^2 = 9 := by
    norm_num [horizontal,axis,EuclideanSpace.single,PiLp.norm_single]
  rw [← e]
  exact horizontal.corrected_psd _ V _ vertical

end Reference
end ShapeAnalysis.FEM
