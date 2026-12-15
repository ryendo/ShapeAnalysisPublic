import TriangleSimplicity.Mixed
import TriangleSimplicity.EdgeGram
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open ShapeAnalysis.Verified Intval2Lean Matrix
variable {d n : ℕ} (G : Frame) (a b : Plane) (E : Fin n → Link d)

def combine {X : Type} [AddCommGroup X] [Module ℝ X] (f : Fin n → X) :
    (Fin n → ℝ) →ₗ[ℝ] X :=
  ∑ i, (LinearMap.toSpanSingleton ℝ X (f i)).comp (LinearMap.proj i)

theorem combo {X : Type} [AddCommGroup X] [Module ℝ X] (f : Fin n → X) (z) :
    combine f z = ∑ i, z i • f i := by
  rw [combine,LinearMap.sum_apply]
  rfl

def V := combine (fun i => column G a b (E i))
def D := combine (fun i => load G a b (E i))

theorem equilibrium (z w) :
    inner ℝ (V G a b E z) (gradZero G.dom w) =
    inner ℝ ((G.grid d).load (D G a b E z)) (valueZero G.dom w) := by
  simp only [V,D,combo,map_sum,map_smul,sum_inner,real_inner_smul_left]
  exact Finset.sum_congr rfl fun i _ => congrArg (z i * ·)
    ((column_exists G a b (E i)).choose_spec.2 w)

theorem constants (p q : Fin (4^d) → ℝ) :
    inner ℝ ((G.grid d).load p) ((G.grid d).load q) =
    ∑ j, area (G.leaf d j).triangle * (p j * q j) := by
  rw [L2.inner_def,(G.grid d).sum_integral (L2.integrable_inner _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  trans ∫ _ : Plane, p j * q j ∂(G.leaf d j).dom.measure
  · apply integral_congr_ae
    filter_upwards [(G.grid d).represents p j,(G.grid d).represents q j] with x e f
    rw [e,f,Real.inner_apply]
  rw [integral_const,smul_eq_mul,Frame.dom,Frame.volume_domain]

/-- A finite sum assembled exclusively from local weights and normals. -/
def pencil (c : ℝ) : Reals n n :=
  Matrix.of fun i k => ∑ j,
    (c * (area (G.leaf d j).triangle * (load G a b (E i) j * load G a b (E k) j)) -
      localGram G a b (E i) (E k) j)

theorem entry (c : ℝ) (i k : Fin n) :
    pencil G a b E c i k =
      c * inner ℝ ((G.grid d).load (load G a b (E i))) ((G.grid d).load (load G a b (E k))) -
      inner ℝ (column G a b (E i)) (column G a b (E k)) := by
  rw [constants,gram,Finset.mul_sum,← Finset.sum_sub_distrib]
  rfl

theorem energy (c : ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ (pencil G a b E c).mulVec z =
    c * ‖(G.grid d).load (D G a b E z)‖^2 - ‖V G a b E z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [V,D,combo,map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,dotProduct,mulVec,entry,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm ((G.grid d).load (load G a b (E i))),real_inner_comm (column G a b (E i))]
  ring

end TriangleSimplicity.Edge
