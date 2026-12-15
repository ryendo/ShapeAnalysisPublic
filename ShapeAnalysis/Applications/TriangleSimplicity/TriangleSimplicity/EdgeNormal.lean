import ShapeAnalysis.Numerics.FEM.RationalP1
import TriangleSimplicity.EdgeAssembly
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open Lattice
variable {d : ℕ}

private theorem normal_scale (G : Frame) (j : Fin (4^d)) :
    ∃ s : ℝ, s^2 = 4^d ∧ ∀ i, (G.leaf d j).normal i = s • G.normal i := by
  induction d generalizing G with
  | zero => exact ⟨1,by norm_num,fun i => by rw [one_smul]; rfl⟩
  | succ d ih =>
    let k := (Frame.address d j).1
    let t : ℝ := if k = none then -2 else 2
    have h (k : Option (Fin 3)) (i) : (G.quarter k).covector i =
        (if k = none then (-2:ℝ) else 2) • G.covector i := by
      have he := (G.quarter k).weight_deriv i 0
      cases k with
      | none =>
        rw [if_pos rfl]
        exact (he.unique (((G.weight_deriv i 0).const_mul 2).const_sub 1)).trans
          (neg_smul (2:ℝ) (G.covector i)).symm
      | some l =>
        rw [if_neg (by simp)]
        exact he.unique (((G.weight_deriv i 0).const_mul 2).sub_const _)
    obtain ⟨s,hs,hg⟩ := ih (G.quarter k) (Frame.address d j).2
    refine ⟨s*t,?_,fun i => ?_⟩
    · rw [mul_pow,hs,pow_succ]
      unfold t
      split <;> ring
    change ((G.quarter k).leaf d (Frame.address d j).2).normal i = _
    rw [hg,Frame.normal,h,map_smul,smul_smul]; rfl

def dx (T : RatTriangle) (j : Fin (4^d)) (p : Node d) : ℚ :=
  (slot d j p.1).elim 0 T.dx

def dy (T : RatTriangle) (j : Fin (4^d)) (p : Node d) : ℚ :=
  (slot d j p.1).elim 0 T.dy

theorem scales (T : RatTriangle) (j : Fin (4^d)) :
    ∃ s : ℝ, s^2 = 4^d ∧ ∀ p : Node d,
      slope T.frame d j p.1 (axis 0) = s * dx T j p ∧
      slope T.frame d j p.1 (axis 1) = s * dy T j p := by
  obtain ⟨s,hs,h⟩ := normal_scale T.frame j
  refine ⟨s,hs,fun p => ?_⟩
  unfold slope dx dy
  cases slot d j p.1 <;> simp [Frame.localGrad,h,axis,
    EuclideanSpace.inner_single_right,T.normal_components]

def detLoad (T : RatTriangle) (e : Link d) (j : Fin (4^d)) : ℚ :=
  2*4^d*(dy T j e.1 * dx T j e.2 - dx T j e.1 * dy T j e.2)

theorem load_eq (T : RatTriangle) (e : Link d) (j : Fin (4^d)) :
    load T.frame (axis 0) (axis 1) e j = (detLoad T e j : ℝ) := by
  obtain ⟨s,hs,h⟩ := scales T j
  rw [load,(h e.1).1,(h e.1).2,(h e.2).1,(h e.2).2,detLoad]
  push_cast
  rw [← hs]
  ring

def rotInner (T : RatTriangle) (j : Fin (4^d)) (p q : Node d) : ℚ :=
  4^d*(dx T j p * dx T j q + dy T j p * dy T j q)

theorem rot_eq (T : RatTriangle) (j : Fin (4^d)) (p q : Node d) :
    inner ℝ (rotation T.frame (axis 0) (axis 1) j p)
      (rotation T.frame (axis 0) (axis 1) j q) = (rotInner T j p q : ℝ) := by
  obtain ⟨s,hs,h⟩ := scales T j
  simp only [rotation,(h p).1,(h p).2,(h q).1,(h q).2,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,rotInner]
  simp [axis,EuclideanSpace.inner_single_right]
  rw [← hs]
  ring

end TriangleSimplicity.Edge
