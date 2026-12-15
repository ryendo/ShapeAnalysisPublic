import ShapeAnalysis.Numerics.FEM.Quartic

/-! Rational endpoint certificates for a coupled three-dimensional pencil. -/
noncomputable section
open Matrix Intval2Lean Set
namespace ShapeAnalysis.Verified

def block (r s t u : ℝ) : Reals 3 3 := !![r,0,u; 0,s,0; u,0,t]

/-- The middle row decouples. Only the first pivot has to be nonzero. -/
theorem block_inertia (r s t u : ℝ) (hr : r ≠ 0) :
    Indexed.negIndex (block r s t u) =
      (if r < 0 then 1 else 0) + (if s < 0 then 1 else 0) +
      (if t - u^2/r < 0 then 1 else 0) := by
  let W : Reals 3 3 := !![1,0,-u/r; 0,1,0; 0,0,1]
  have hw : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [W, det_fin_three]
  have he : Indexed.congruence (block r s t u) W = diagonal ![r,s,t-u^2/r] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Indexed.congruence, block, W, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  rw [← Indexed.neg_congruence _ _ hw, he, Indexed.neg_diagonal,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_three]
  by_cases h : r < 0 <;> by_cases k : s < 0 <;> simp [h,k]

end ShapeAnalysis.Verified

namespace ShapeAnalysis.FEM.Reference.Quartic
open Verified

def r (t : ℝ) := 81/10 - t * (729/560)
def s (t : ℝ) := 729/70 - t * (2187/2800)
def z (t : ℝ) := 162/35 - t * (729/2800)

theorem lower_shift (t : ℝ) :
    pencil.A - t • pencil.B = block (r t) (s t) (z t) (81/70) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pencil, block, r, s, z]

theorem upper_shift (t : ℝ) :
    t • pencil.B - pencil.A = block (-(r t)) (-(s t)) (-(z t)) (-(81/70)) := by
  rw [← neg_sub, lower_shift]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

def boxes : Fin 3 → Box :=
  ![⟨58898990/10000000, 58898991/10000000⟩,
    ⟨40/3, 40/3⟩, ⟨181101009/10000000, 181101010/10000000⟩]

theorem counts (i : Fin 3) :
    Indexed.negIndex (pencil.A - ((boxes i).lo:ℝ) • pencil.B) = i.val ∧
    Indexed.negIndex (((boxes i).hi:ℝ) • pencil.B - pencil.A) = 3 - 1 - i.val := by
  rw [lower_shift, upper_shift, block_inertia, block_inertia] <;>
    fin_cases i <;> norm_num [boxes, r, s, z]

theorem ranked (i : Fin 3) :
    Indexed.RankedEigenvalue pencil.A pencil.B i (boxes i) :=
  Indexed.ranked_of_inertia pencil.symmetric pencil.mass i _ (counts i).1.le (counts i).2.le

theorem upper (i : Fin 3) :
    Triangle.eigenvalue frame.triangle (ordinal i) ≤ ((boxes i).hi:ℝ) :=
  conforming.some.upper i _ (counts i).2.le

theorem first : Triangle.eigenvalue frame.triangle 1 ≤ 58898991/10000000 := by
  have h : Triangle.eigenvalue frame.triangle 1 ≤ ((boxes 0).hi:ℝ) := upper 0
  norm_num [boxes] at h
  exact h

theorem second : Triangle.eigenvalue frame.triangle 2 ≤ 40/3 := by
  have h : Triangle.eigenvalue frame.triangle 2 ≤ ((boxes 1).hi:ℝ) := upper 1
  norm_num [boxes] at h
  exact h

theorem third : Triangle.eigenvalue frame.triangle 3 ≤ 18110101/1000000 := by
  have h : Triangle.eigenvalue frame.triangle 3 ≤ ((boxes 2).hi:ℝ) := upper 2
  change Triangle.eigenvalue frame.triangle 3 ≤ ((181101010/10000000:ℚ):ℝ) at h
  norm_num at h
  exact h

end ShapeAnalysis.FEM.Reference.Quartic
