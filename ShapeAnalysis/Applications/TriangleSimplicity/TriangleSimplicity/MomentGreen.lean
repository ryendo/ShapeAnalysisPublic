import TriangleSimplicity.MomentIntegral

/-! Polynomial Green identities. The boundary terms cancel because
the covariance matrix of the three vertices has zero normal component. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi


def dx (i j : ℕ) := (i:ℝ) • m (i-1) j
def dy (i j : ℕ) := (j:ℝ) • m i (j-1)
def Lx (i j : ℕ) := ((i:ℝ)+j+3) • m (i+1) j - ((i:ℝ)+1) • m i j
def Ly (i j : ℕ) := ((i:ℝ)+j+3) • m i (j+1) - ((j:ℝ)+1) • m i j

def Xcol (i j : ℕ) := (i:ℝ) • m i j - ((i:ℝ)+j) • m (i+1) j
def Ycol (i j : ℕ) := (j:ℝ) • m i j - ((i:ℝ)+j) • m i (j+1)
def rate (n : ℕ) := (n:ℝ)*(n+2)
def imageL (i j : ℕ) := rate (i+j) • m i j - (i:ℝ) • dx i j - (j:ℝ) • dy i j

structure Grad (f a b : H) : Prop where
  x (i j : ℕ) : inner ℝ a (m (i+1) j) - inner ℝ a (m (i+2) j) -
    inner ℝ b (m (i+1) (j+1)) = inner ℝ f (Lx i j)
  y (i j : ℕ) : inner ℝ b (m i (j+1)) - inner ℝ b (m i (j+2)) -
    inner ℝ a (m (i+1) (j+1)) = inner ℝ f (Ly i j)

theorem weak {f a b : H}
    (hx : ∀ i j, inner ℝ a (m i j) = -inner ℝ f (dx i j))
    (hy : ∀ i j, inner ℝ b (m i j) = -inner ℝ f (dy i j)) : Grad f a b := by
  constructor <;> intro i j <;>
    simp only [hx,hy,dx,dy,Lx,Ly,Nat.add_sub_cancel,show i+2-1=i+1 by omega,
      show j+2-1=j+1 by omega,inner_sub_right,real_inner_smul_right] <;> push_cast <;> ring

theorem dx_m (i j p q : ℕ) :
    inner ℝ (dx i j) (m (p+1) q) = i*moment (i+p) (j+q) := by
  cases i
  · simp [dx]
  · simp only [dx,Nat.succ_sub_one,Nat.add_zero,real_inner_smul_left,gram,Nat.succ_add,Nat.add_succ]

theorem dy_m (i j p q : ℕ) :
    inner ℝ (dy i j) (m p (q+1)) = j*moment (i+p) (j+q) := by
  cases j
  · simp [dy]
  · simp only [dy,Nat.succ_sub_one,Nat.add_zero,real_inner_smul_left,gram,Nat.succ_add,Nat.add_succ]

theorem polynomial (i j) : Grad (m i j) (dx i j) (dy i j) := by
  constructor
  · intro p q
    rw [dx_m,dx_m,dy_m,Lx,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      gram,gram,← Nat.add_assoc]
    have e := raise_x (i+p) (j+q)
    push_cast at e
    linarith only [e]
  · intro p q
    rw [dy_m,dy_m,dx_m,Ly,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      gram,gram,← Nat.add_assoc]
    have e := raise_y (i+p) (j+q)
    push_cast at e
    linarith only [e]

theorem flux_x (i j p q) : inner ℝ (Xcol i j) (m p q) = inner ℝ (m i j) (Lx p q) := by
  simp only [Xcol,Lx,inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    gram,show i+1+p=i+p+1 by omega,← Nat.add_assoc]
  have e := raise_x (i+p) (j+q)
  push_cast at e
  linarith only [e]

theorem flux_y (i j p q) : inner ℝ (Ycol i j) (m p q) = inner ℝ (m i j) (Ly p q) := by
  simp only [Ycol,Ly,inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    gram,show j+1+q=j+q+1 by omega,← Nat.add_assoc]
  have e := raise_y (i+p) (j+q)
  push_cast at e
  linarith only [e]

theorem Grad.dual {f a b} (e : Grad f a b) (i j : ℕ) :
    inner ℝ a (Xcol i j) + inner ℝ b (Ycol i j) = inner ℝ f (imageL i j) := by
  have hx := e.x (i-1) j
  have hy := e.y i (j-1)
  cases i <;> cases j <;>
    simp only [Xcol,Ycol,imageL,rate,dx,dy,Lx,Ly,inner_sub_right,real_inner_smul_right,
      Nat.add_sub_cancel,Nat.zero_sub] at hx hy ⊢ <;> push_cast at hx hy ⊢
  · ring
  · rename_i j
    linear_combination ((j:ℝ)+1)*hy
  · rename_i i
    linear_combination ((i:ℝ)+1)*hx
  · rename_i i j
    linear_combination ((i:ℝ)+1)*hx + ((j:ℝ)+1)*hy

end TriangleSimplicity.Moments
