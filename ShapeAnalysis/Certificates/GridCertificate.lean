import ShapeAnalysis.Numerics.FEM.Sweep
import ShapeAnalysis.Numerics.FEM.Refinement
import ShapeAnalysis.Numerics.FEM.QuarticBounds
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! A load-by-load hypercircle reduction, with canonical trial solutions. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix
namespace ShapeAnalysis.Verified.Conforming
variable {d n m : ℕ} {Ω : EuclideanDomain d} {P : Pencil n} {V : Conforming Ω P}

namespace Reconstruction
variable {H : ℝ} (R : V.Reconstruction m H)

def defectMap := R.flux - (gradZero Ω).toLinearMap.comp (V.embed.comp R.trial)

def gram : Reals m m := Matrix.gram ℝ (fun i => R.defect ((Pi.basisFun ℝ (Fin m)) i))

theorem gram_eq (x : Fin m → ℝ) : ‖R.defect x‖^2 = x ⬝ᵥ R.gram.mulVec x := by
  let B := Pi.basisFun ℝ (Fin m)
  have he : (∑ i, x i • R.defect (B i)) = R.defect x := by
    change (∑ i, x i • R.defectMap (B i)) = R.defectMap x
    simpa only [map_sum,map_smul,Pi.basisFun_repr,B] using congrArg R.defectMap (B.sum_repr x)
  have h := Matrix.star_dotProduct_gram_mulVec (fun i => R.defect (B i)) x x
  rw [star_trivial,he,real_inner_self_eq_norm_sq] at h
  exact h.symm

end Reconstruction
end ShapeAnalysis.Verified.Conforming

namespace ShapeAnalysis.FEM
open Verified

namespace Sweep
variable {Ω : EuclideanDomain 2} {n m : ℕ} {P : Pencil n}
  (s : Sweep Ω) (S : Cells Ω m) (V : Conforming Ω P)

/-- The data and balance obligations are discharged by the partition and the sweep. -/
def reconstruct {h : ℝ} (hd : S.Width h) : V.Reconstruction m (h^2) where
  load := S.load
  flux := s.flux S
  trial := V.solve.comp (s.flux S)
  data := S.approximation hd
  balance := s.flux_balance S

theorem enclosure {h K : ℝ} (hd : S.Width h) (hK : 0 ≤ K)
    (hg : (K • S.mass - (s.reconstruct S V hd).gram).PosSemidef)
    (i : Fin n) (b : Box) (hl : 0 ≤ (b.lo:ℝ))
    (hlo : Indexed.negIndex (P.A - (b.lo:ℝ) • P.B) ≤ i.val)
    (hup : Indexed.negIndex ((b.hi:ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    SpecGeo.level Ω (ordinal i) ∈ Icc ((b.lo:ℝ) / (1 + (b.lo:ℝ)*(h^2+K))) (b.hi:ℝ) := by
  let R := s.reconstruct S V hd
  exact R.enclosure (sq_nonneg _) hK (R.of_psd _ _ S.load_mass R.gram_eq hg)
    i b hl hlo hup

end Sweep

namespace Reference

def horizontal : Sweep domain where
  v := axis 0
  length := 3
  nonneg := by norm_num
  exits x hx hy := by
    obtain ⟨_,hb,hc⟩ := (coords x).mp hx
    have h := ((coords _).mp hy).1
    simp [axis] at h
    linarith

/-- The trial dimension is independent of the depth of the data mesh. -/
def gridReconstruction {n : ℕ} {P : Pencil n} (V : Conforming domain P) (d : ℕ) :=
  horizontal.reconstruct (frame.grid d) V (frame.grid_width edges d)

theorem refined_enclosure {n : ℕ} {P : Pencil n} (V : Conforming domain P) (d : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hg : (K • (frame.grid d).mass - (gridReconstruction V d).gram).PosSemidef)
    (i : Fin n) (b : Box) (hl : 0 ≤ (b.lo:ℝ))
    (hlo : Indexed.negIndex (P.A - (b.lo:ℝ) • P.B) ≤ i.val)
    (hup : Indexed.negIndex ((b.hi:ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    Triangle.eigenvalue frame.triangle (ordinal i) ∈
      Icc ((b.lo:ℝ) / (1 + (b.lo:ℝ)*(18/4^d+K))) (b.hi:ℝ) := by
  have h := horizontal.enclosure (frame.grid d) V (frame.grid_width edges d) hK hg i b hl hlo hup
  have he : (Real.sqrt 18 / 2^d)^2 = (18:ℝ)/4^d := by
    rw [div_pow,Real.sq_sqrt (by norm_num),← pow_mul,mul_comm d,pow_mul]; norm_num
  rw [he] at h
  exact h

theorem quartic_enclosure (V : Conforming domain Quartic.pencil) (d : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hg : (K • (frame.grid d).mass - (gridReconstruction V d).gram).PosSemidef)
    (i : Fin 3) :
    Triangle.eigenvalue frame.triangle (ordinal i) ∈
      Icc (((Quartic.boxes i).lo:ℝ) / (1+((Quartic.boxes i).lo:ℝ)*(18/4^d+K)))
        ((Quartic.boxes i).hi:ℝ) := by
  apply refined_enclosure V d hK hg i (Quartic.boxes i) _ (Quartic.counts i).1.le (Quartic.counts i).2.le
  fin_cases i <;> norm_num [Quartic.boxes]

end Reference
end ShapeAnalysis.FEM
