import TriangleSimplicity.Certificates
import ShapeAnalysis.Numerics.FEM.QuarticBounds
import ShapeAnalysis.Certificates.FanCertificate

/-! An end-to-end example on the reference triangle. The three-cell
dual bound is deliberately coarse. Neither witness uses the sine spectrum. -/
noncomputable section
namespace TriangleSimplicity.Certificates.Example
open ShapeAnalysis ShapeAnalysis.Verified ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open ShapeAnalysis.FEM.Frame SpectralGeometry SpectralGeometry.Sobolev
open MeasureTheory Matrix Intval2Lean
set_option maxHeartbeats 800000

def top : LDL 3 where
  support _ := {0}
  weight _ j := if j = 1 then 0 else -1/8
  pivot := ![324/35,0,-729/560]

def bottom : LDL 3 where
  support _ := {0}
  weight _ j := if j = 1 then 1 else 7
  pivot := ![-1/72,0,3/4]

theorem upperId (i j : Fin 3) :
    ((40/3:ℝ) • Quartic.pencil.B - Quartic.pencil.A) i j = (top.entry i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Quartic.pencil, LDL.entry, LDL.column, LDL.factor, Fin.lt_def, top, diagonal_apply]

def primal : Upper frame.triangle (40/3) where
  n := 3
  size := by decide
  P := Quartic.pencil
  V := Quartic.conforming.some
  F := top
  identity := upperId
  count := by decide +kernel

abbrev S := frame.cells center

theorem load_eq (z) : S.load z = frame.load center z := by
  apply Lp.ext
  have transfer (p : Plane → Prop) (h : ∀ i, ∀ᵐ x ∂(S.cell i).measure, p x) :
      ∀ᵐ x ∂(Triangle.domain frame.triangle).measure, p x := by
    rw [S.split,Measure.ae_sum_iff]
    exact h
  exact transfer _ fun i => (S.represents z i).trans ((frame.represents center z i).symm)

def correction : Reals 3 3 := vecMulVec Fan.r Fan.r - Matrix.of (fun _ _ => 1/24)
def gram : Reals 3 3 := (1/6:ℝ) • S.mass - correction

theorem lowerId (i j : Fin 3) :
    ((1/6:ℝ) • S.mass - gram) i j = (bottom.entry i j : ℝ) := by
  rw [gram,sub_sub_cancel]
  fin_cases i <;> fin_cases j <;>
    norm_num [correction,Fan.r, LDL.entry, LDL.column, LDL.factor, Fin.lt_def, bottom]

theorem fluxGram (z) : ‖frame.flux z‖^2 = z ⬝ᵥ gram.mulVec z := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (Fan.orthogonal z (Fan.trial z))
  have he : Fan.defect z + gradZero domain (Fan.V.embed (Fan.trial z)) = frame.flux z :=
    sub_add_cancel _ _
  rw [he,← sq,← sq,← sq,Fan.defect_norm_sq,Fan.energy] at h
  rw [h,gram,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← S.load_mass, load_eq,Fan.load_gram]
  simp [Fan.trial,mean,Fan.M,correction,Fan.r,mulVec,dotProduct,Fin.sum_univ_three,diagonal_apply]
  ring

def dual : Lower frame.triangle (6/109) where
  n := 3
  S := S
  h := Real.sqrt 18
  c := 1/6
  width := Fan.width
  nonneg := by norm_num
  pos := by positivity
  loss := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  flux := frame.flux
  balance z w := by rw [load_eq]; exact frame.balance center z w
  G := gram
  gram := fluxGram
  F := bottom
  identity := lowerId
  count := by decide +kernel

theorem endpoints :
    Triangle.eigenvalue frame.triangle 2 ≤ 40/3 ∧ 6/109 ≤ Triangle.eigenvalue frame.triangle 3 :=
  ⟨primal.sound, dual.sound⟩

end TriangleSimplicity.Certificates.Example
