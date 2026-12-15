import TriangleSimplicity.Trio

/-! Orthogonal decomposition in mass and energy. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open Collapse Doublet
namespace Trio
variable {a b : ℝ} (R : Trio a b)

def lift : Three →ₗ[ℝ] V E where
  toFun z := z.1.1 • R.g + z.1.2 • R.u + z.2 • R.v
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply]

def coeff : V E →ₗ[ℝ] Three where
  toFun w := ((ip R.g w,ip R.u w),ip R.v w)
  map_add' := by intros; simp [ip,inner_add_right]
  map_smul' := by intros; simp [ip,real_inner_smul_right]

theorem gu : ip R.g R.u = 0 := P.mass_orthogonal
  (show Doublet.ground ≠ Doublet.level from ne_of_lt
    (lt_of_le_of_lt Doublet.levels.2.1 (by linarith [Doublet.levels.2.2.1]))) R.sg R.su

theorem gv : ip R.g R.v = 0 := P.mass_orthogonal
  (show Doublet.ground ≠ Doublet.level from ne_of_lt
    (lt_of_le_of_lt Doublet.levels.2.1 (by linarith [Doublet.levels.2.2.1]))) R.sg R.sv

theorem cross : ip R.u R.g = 0 ∧ ip R.v R.g = 0 ∧ ip R.v R.u = 0 := by
  have aux (v w : V E) : ip w v = ip v w := real_inner_comm _ _
  exact ⟨(aux _ _).trans R.gu,(aux _ _).trans R.gv,(aux _ _).trans R.uv⟩

theorem read (z : Three) : R.coeff (R.lift z) = z := by
  have self (w : V E) : ip w w = mass w := real_inner_self_eq_norm_sq _
  have p (w : V E) : ip w (R.lift z) =
      z.1.1*ip w R.g + z.1.2*ip w R.u + z.2*ip w R.v := by
    simp [ip,lift,inner_add_right,real_inner_smul_right]
  change ((ip R.g (R.lift z),ip R.u (R.lift z)),ip R.v (R.lift z)) = z
  simp only [p,self,R.gu,R.gv,R.uv,R.cross.1,R.cross.2.1,R.cross.2.2,R.mg,R.mu,R.mv]
  simp

theorem mass_pair (z : Three) (w : V E) :
    ip (R.lift z) w = z.1.1*(R.coeff w).1.1 + z.1.2*(R.coeff w).1.2 +
      z.2*(R.coeff w).2 := by
  simp [ip,lift,coeff,inner_add_left,real_inner_smul_left]

theorem energy_pair (z : Three) (w : V E) :
    inner ℝ (gradZero Ω (R.lift z)) (gradZero Ω w) =
      z.1.1*(Doublet.ground*(R.coeff w).1.1) + z.1.2*(Doublet.level*(R.coeff w).1.2) +
      z.2*(Doublet.level*(R.coeff w).2) := by
  have h {l : ℝ} {u : V E} (hu : u ∈ sol l) :
      inner ℝ (gradZero Ω u) (gradZero Ω w) = l*ip u w := hu w
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,
    inner_add_left,real_inner_smul_left,h R.sg,h R.su,h R.sv]
  rfl

theorem mass_eq (z) : mass (R.lift z) = m0 z := by
  rw [mass,← real_inner_self_eq_norm_sq,← ip,R.mass_pair,R.read,m0]
  ring

theorem energy_eq (z) : energy (R.lift z) = a0 z := by
  rw [energy,← real_inner_self_eq_norm_sq,R.energy_pair,R.read,a0]
  ring

theorem decomp (z) (w) (h : R.coeff w = 0) :
    mass (R.lift z + w) = m0 z + mass w ∧ energy (R.lift z + w) = a0 z + energy w := by
  constructor
  · rw [mass,map_add,norm_add_sq_real,← mass,← mass,← ip,R.mass_pair,h,R.mass_eq]
    simp
  · rw [energy,map_add,norm_add_sq_real,← energy,← energy,R.energy_pair,h,R.energy_eq]
    simp

end Trio
end TriangleSimplicity.Equi
