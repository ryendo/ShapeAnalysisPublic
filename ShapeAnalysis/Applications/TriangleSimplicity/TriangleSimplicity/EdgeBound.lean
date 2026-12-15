import TriangleSimplicity.Rounding
import TriangleSimplicity.EdgeAssembly
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open ShapeAnalysis.Verified Intval2Lean Matrix Certificates
variable {d n : ℕ}

/-- Strict residual reserves rule out degeneracy on the nonnegative subspace
even when there is no prior proof of independence of the edge columns. -/
theorem strict_form {A C R : Reals n n} {r : Fin n → ℝ}
    (he : A = C + diagonal r + R) (h : ∀ i, reserve R i < r i)
    (z : Fin n → ℝ) (hz : z ≠ 0) : z ⬝ᵥ C.mulVec z < z ⬝ᵥ A.mulVec z := by
  have hi : (∑ i, reserve R i * (z i)^2) < z ⬝ᵥ (diagonal r).mulVec z := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    rw [dotProduct]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · rw [mulVec_diagonal]
      nlinarith only [mul_le_mul_of_nonneg_right (h j).le (sq_nonneg (z j))]
    rw [mulVec_diagonal]
    change z i ≠ 0 at hi
    nlinarith only [mul_lt_mul_of_pos_right (h i) (sq_pos_of_ne_zero hi)]
  rw [he,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add]
  linarith only [hi,loss R z]

variable (G : Frame) (a b : Plane) (E : Fin n → Link d)

def factors (F : LDL n) : Reals n n := Matrix.of fun i j => (F.entry i j : ℝ)

/-- Finite test on a dyadic lattice, allowing arbitrary column ordering.
No weak-form, projection or mesh conformity assumptions are needed. -/
def mixed {h c l : ℝ} (hd : ∀ i j, ‖G.vertex i - G.vertex j‖ ≤ h)
    (hc : 0 ≤ c) (hp : 0 < (h / 2^d)^2 + c) (hl : l*((h / 2^d)^2+c) ≤ 1)
    (F : LDL n) (hk : F.count + (4^d-2) ≤ n)
    (R : Reals n n) (r : Fin n → ℝ)
    (he : pencil G a b E c = factors F + diagonal r + R)
    (hr : ∀ i, reserve R i < r i) : Mixed G.triangle l where
  m := 4^d
  n := n
  S := G.grid d
  h := h / 2^d
  c := c
  width := G.grid_width hd d
  nonneg := hc
  pos := hp
  loss := hl
  flux := V G a b E
  load := D G a b E
  balance := equilibrium G a b E
  F := F
  kernel z hD hV hz := by
    by_contra hn
    have e := strict_form he hr z hn
    rw [energy,hD,hV,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at e
    exact e.not_ge hz
  lower z := (lower_form he (fun i => (hr i).le) z).trans_eq (energy G a b E c z)
  count := hk

theorem lower {h c l : ℝ} (hd : ∀ i j, ‖G.vertex i - G.vertex j‖ ≤ h)
    (hc : 0 ≤ c) (hp : 0 < (h / 2^d)^2 + c) (hl : l*((h / 2^d)^2+c) ≤ 1)
    (F : LDL n) (hk : F.count + (4^d-2) ≤ n)
    (R : Reals n n) (r : Fin n → ℝ)
    (he : pencil G a b E c = factors F + diagonal r + R)
    (hr : ∀ i, reserve R i < r i) : l ≤ eigenvalue G.triangle 3 :=
  (mixed G a b E hd hc hp hl F hk R r he hr).sound

end TriangleSimplicity.Edge
