import ShapeAnalysis.Numerics.FEM.P1Bounds
import ShapeAnalysis.Numerics.FEM.Coordinates

/-! Pass from exact rational matrices to the physical Ritz pencil. -/
noncomputable section
open Matrix Intval2Lean
namespace ShapeAnalysis.FEM.RatTriangle
open ShapeAnalysis.FEM.Lattice
variable (T : RatTriangle) {d n : ℕ} (E : Numbering d n)

theorem normal_components (i k) :
    T.frame.normal i k = if k = 0 then (T.dx i:ℝ) else (T.dy i:ℝ) := by
  have h : T.frame.covector i (EuclideanSpace.single k 1) = T.frame.normal i k := by
    rw [← InnerProductSpace.toDual_symm_apply,EuclideanSpace.inner_single_right]
    simp [Frame.normal]
  rw [← h]
  change (T.dx i:ℝ) * (EuclideanSpace.single k (1:ℝ) : Plane) 0 +
    (T.dy i:ℝ) * (EuclideanSpace.single k (1:ℝ) : Plane) 1 = _
  fin_cases k <;> simp

theorem inner_eq (i j) :
    inner ℝ (T.frame.normal i) (T.frame.normal j) = (T.energy i j:ℝ) := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,normal_components,energy,mul_comm]

def realMatrix (A : Matrix (Fin n) (Fin n) ℚ) : Reals n n := Matrix.of fun i j => (A i j:ℝ)

theorem stiffness_eq : (T.frame.p1Pencil E).A =
    Triangle.area T.frame.triangle • realMatrix (T.stiffness E) := by
  ext i j
  change assemble d T.frame.stiff (E.node i) (E.node j) =
    Triangle.area T.frame.triangle * (↑(assemble d T.energy (E.node i) (E.node j)):ℝ)
  simp only [assemble,Rat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases slot d a (E.node i) <;> cases slot d a (E.node j) <;>
    simp [entry,Frame.stiff,inner_eq]

theorem mass_eq : (T.frame.p1Pencil E).B =
    Triangle.area T.frame.triangle • realMatrix (mass E) := by
  ext i j
  change T.frame.massMatrix E i j = Triangle.area T.frame.triangle * (mass E i j:ℝ)
  simp [Frame.massMatrix,Frame.massScale,mass]
  ring

theorem neg_scale (A : Reals n n) {c : ℝ} (hc : 0 < c) :
    Indexed.negIndex (c • A) = Indexed.negIndex A := by
  let W : Reals n n := Real.sqrt c • (1 : Reals n n)
  have hw : IsUnit W := by
    rw [isUnit_iff_isUnit_det]
    simp [W,(Real.sqrt_pos.mpr hc).ne']
  have he : Indexed.congruence A W = c • A := by
    simp [Indexed.congruence,W,smul_smul,Real.mul_self_sqrt hc.le]
  rw [← he,Indexed.neg_congruence _ _ hw]

theorem lower_index (t : ℝ) :
    Indexed.negIndex ((T.frame.p1Pencil E).A - t • (T.frame.p1Pencil E).B) =
    Indexed.negIndex (realMatrix (T.stiffness E) - t • realMatrix (mass E)) := by
  rw [T.stiffness_eq,T.mass_eq,smul_comm t,← smul_sub,neg_scale _ (Triangle.area_pos _)]

theorem upper_index (t : ℝ) :
    Indexed.negIndex (t • (T.frame.p1Pencil E).B - (T.frame.p1Pencil E).A) =
    Indexed.negIndex (t • realMatrix (mass E) - realMatrix (T.stiffness E)) := by
  rw [T.stiffness_eq,T.mass_eq,smul_comm t,← smul_sub,neg_scale _ (Triangle.area_pos _)]

end ShapeAnalysis.FEM.RatTriangle
