import TriangleSimplicity.MomentProducts
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open Tag

structure Entries where
  m : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def entries (A B : List ℤ) : Entries :=
  ⟨pairZ val val A B, pairZ fst fst A B,
    pairZ fst snd A B + pairZ snd fst A B, pairZ snd snd A B⟩

def slack (x y t : ℤ) (w : Entries) : ℤ :=
  (50000*t-50000)*w.m-((x*x+y)*w.a - 1000*x*w.b + 1000000*w.c)

def bound (x y t : ℤ) (a b c : Entries) :=
  let u := slack x y t a
  let v := slack x y t b
  let w := slack x y t c
  decide (0 < u ∧ v*v < u*w)

def bil (x y t : ℝ) (a b : State) :=
  (t-0.05)*inner ℝ (op val a) (op val b) -
    ((x^2+y)*inner ℝ (op fst a) (op fst b) -
     x*(inner ℝ (op fst a) (op snd b) + inner ℝ (op snd a) (op fst b)) +
     inner ℝ (op snd a) (op snd b))

theorem bil_symm (x y t : ℝ) (a b : State) :
    bil x y t a b = bil x y t b a := by
  unfold bil
  rw [real_inner_comm (op val a),real_inner_comm (op fst a) (op fst b),
      real_inner_comm (op snd a) (op snd b),real_inner_comm (op fst a) (op snd b),
      real_inner_comm (op snd a) (op fst b),add_comm (inner ℝ (op snd a) _)]

theorem bil_diag (x y t : ℝ) (a : State) :
    bil x y t a a = (t-0.05)*mass a - form x (x^2+y) a := by
  rw [bil,form_eq,mass,Q,← real_inner_self_eq_norm_sq,real_inner_comm (op fst a) (op snd a)]
  simp only [op,Ω]
  ring

theorem slack_eq (x y t : ℤ) (A B : List ℤ) :
    (slack x y t (entries A B):ℝ)*h =
    1000000*(fac 7:ℝ)*bil ((x:ℝ)/1000) ((y:ℝ)/1000000) ((t:ℝ)/20) (trial A) (trial B) := by
  simp only [slack,entries,Int.cast_sub,Int.cast_add,Int.cast_mul,sub_mul,add_mul]
  simp only [mul_assoc,add_mul,pair_eq]
  unfold bil
  push_cast
  ring

end TriangleSimplicity.Moments
