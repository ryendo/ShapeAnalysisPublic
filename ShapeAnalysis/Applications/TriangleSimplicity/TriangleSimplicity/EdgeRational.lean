import TriangleSimplicity.EdgeNormal
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open Lattice Matrix
variable {d n : ℕ} (T : RatTriangle)

def pairQ (j : Fin (4^d)) (p q r s : Node d) : ℚ :=
  ((Lattice.entry Frame.massUnit (slot d j p.1) (slot d j r.1) : ℤ) : ℚ) *
    rotInner T j q s / 12

def gramQ (e f : Link d) (j : Fin (4^d)) : ℚ :=
  (pairQ T j e.1 e.2 f.1 f.2 - pairQ T j e.1 e.2 f.2 f.1) -
  (pairQ T j e.2 e.1 f.1 f.2 - pairQ T j e.2 e.1 f.2 f.1)

/-- The local physical form divided by the common area of a leaf. -/
def elementQ (c : ℚ) (e f : Link d) (j : Fin (4^d)) : ℚ :=
  c * (detLoad T e j * detLoad T f j) - gramQ T e f j

def matrixQ (c : ℚ) (E : Fin n → Link d) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i k => ∑ j, elementQ T c (E i) (E k) j

theorem gram_scale (e f : Link d) (j : Fin (4^d)) :
    localGram T.frame (axis 0) (axis 1) e f j =
    area (T.frame.leaf d j).triangle * (gramQ T e f j : ℝ) := by
  simp only [localGram,moment,Frame.massScale,rot_eq,gramQ,pairQ]
  push_cast
  ring

theorem scale (c : ℚ) (E : Fin n → Link d) :
    pencil T.frame (axis 0) (axis 1) E c =
      (area T.frame.triangle / 4^d) • RatTriangle.realMatrix (matrixQ T c E) := by
  ext i k
  simp only [pencil,RatTriangle.realMatrix,matrixQ,Matrix.smul_apply,smul_eq_mul,
    of_apply,Rat.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [load_eq,load_eq,gram_scale,Frame.leaf_area,elementQ]
  push_cast
  ring

end TriangleSimplicity.Edge
