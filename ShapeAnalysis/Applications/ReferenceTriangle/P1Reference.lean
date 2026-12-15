import ShapeAnalysis.Numerics.FEM.RationalP1

/-! A full three-node test of assembly, singular endpoint inertia and the
comparison with the original Dirichlet problem. -/
open Matrix Intval2Lean Set
namespace ShapeAnalysis.FEM.Reference.P1
open Verified ShapeAnalysis.FEM.Lattice RatTriangle

def T : RatTriangle where
  x := ![2,-1,-1]
  y := ![-1,2,-1]
  valid := by decide +kernel

def E : Numbering 2 3 := enumerate 2

theorem stiffness_table : T.stiffness E =
    !![8/9,-2/9,-2/9; -2/9,8/9,0; -2/9,0,8/9] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem mass_table : mass E =
    !![1/16,1/96,1/96; 1/96,1/16,1/96; 1/96,1/96,1/16] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

noncomputable section
theorem triangle_eq : T.frame.triangle = frame.triangle := by
  suffices h : T.frame.vertex = frame.vertex from by
    simp [Frame.triangle,h]
  funext i
  ext k
  fin_cases i <;> fin_cases k <;> norm_num [RatTriangle.frame,vertex,T,Reference.frame,point]

def pencil := T.frame.p1Pencil E

def arrow (r s u : ℝ) : Reals 3 3 := !![r,u,u; u,r,s; u,s,r]

theorem arrow_inertia (r s u : ℝ) (hr : r ≠ 0) :
    Indexed.negIndex (arrow r s u) =
      (if r < 0 then 1 else 0) + (if 2*(r-s) < 0 then 1 else 0) +
      (if 2*(r+s) - (2*u)^2/r < 0 then 1 else 0) := by
  let W : Reals 3 3 := !![1,0,0; 0,1,1; 0,-1,1]
  have hw : IsUnit W := by
    rw [isUnit_iff_isUnit_det]
    simp [W,det_fin_three]
  have he : Indexed.congruence (arrow r s u) W = block r (2*(r-s)) (2*(r+s)) (2*u) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Indexed.congruence,block,arrow,W,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  rw [← Indexed.neg_congruence _ _ hw,he,block_inertia _ _ _ _ hr]

def r (t : ℝ) := 8/9 - t*(1/16)
def s (t : ℝ) := -t*(1/96)
def u (t : ℝ) := -2/9 - t*(1/96)

theorem lower_shift (t : ℝ) :
    realMatrix (T.stiffness E) - t • realMatrix (mass E) = arrow (r t) (s t) (u t) := by
  rw [stiffness_table,mass_table]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [realMatrix,arrow,r,s,u]

theorem upper_shift (t : ℝ) :
    t • realMatrix (mass E) - realMatrix (T.stiffness E) = arrow (-(r t)) (-(s t)) (-(u t)) := by
  rw [← neg_sub,lower_shift]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [arrow]

def boxes : Fin 3 → Box :=
  ![⟨69511309/10000000,69511310/10000000⟩,⟨256/15,256/15⟩,
    ⟨229155357/10000000,229155358/10000000⟩]

theorem counts (i : Fin 3) :
    Indexed.negIndex (pencil.A - ((boxes i).lo:ℝ) • pencil.B) = i.val ∧
    Indexed.negIndex (((boxes i).hi:ℝ) • pencil.B - pencil.A) = 3 - 1 - i.val := by
  unfold pencil
  rw [T.lower_index,T.upper_index,lower_shift,upper_shift,arrow_inertia,arrow_inertia] <;>
    fin_cases i <;> norm_num [boxes,r,s,u]

theorem ranked (i : Fin 3) :
    Indexed.RankedEigenvalue pencil.A pencil.B i (boxes i) :=
  Indexed.ranked_of_inertia pencil.symmetric pencil.mass i _ (counts i).1.le (counts i).2.le

theorem enclosure (i : Fin 3) (k : ℕ) :
    Triangle.eigenvalue frame.triangle (ordinal i) ∈ Icc
      (((boxes i).lo:ℝ) / (1 + ((boxes i).lo:ℝ) * (18/4^k + 9/2))) ((boxes i).hi:ℝ) := by
  have hd : ∀ i j, ‖T.frame.vertex i - T.frame.vertex j‖ ≤ Real.sqrt 18 := by
    have h : T.frame.vertex = frame.vertex := congrArg (fun U : Triangle => U.points) triangle_eq
    rw [h]
    exact edges
  have hl : 0 ≤ ((boxes i).lo:ℝ) := by fin_cases i <;> norm_num [boxes]
  have h := T.frame.p1_enclosure E 2 k hd i _ hl (counts i).1.le (counts i).2.le
  rw [triangle_eq,Real.sq_sqrt (by norm_num),← real_inner_self_eq_norm_sq,T.inner_eq] at h
  have he : ((T.energy 2 2:ℝ))⁻¹ = 9/2 := by
    rw [show T.energy 2 2 = 2/9 by decide +kernel]
    norm_num
  rw [he] at h
  exact h

end
end ShapeAnalysis.FEM.Reference.P1
