import TriangleSimplicity.Transplant

/-! The two-by-two diagonalization, including the coordinate-axis directions. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open Doublet Collapse

def diagX (a b : ℝ) := 6561/400*(a+√3*b)
def diagY (a b : ℝ) := 6561/400*(b-√3*a)
def quad (a b r t : ℝ) := diagX a b*(r^2-t^2)+2*diagY a b*r*t

theorem circle {a b : ℝ} (hab : a^2+b^2 = 1) :
    diagX a b ^2 + diagY a b ^2 = splitRate^2 := by
  have he := Doublet.matrix (t := 0) hab
  dsimp at he
  unfold diagX diagY
  linear_combination -he

theorem rotate {a b : ℝ} (hab : a^2+b^2 = 1) :
    ∃ s t : ℝ, s^2+t^2 = 1 ∧ ∀ u v : ℝ,
      quad a b (s*u-t*v) (t*u+s*v) = splitRate*(v^2-u^2) := by
  let p := diagX a b
  let q := diagY a b
  let K := splitRate
  have hk : 0 < K := by norm_num [K,splitRate]
  have h : p^2+q^2=K^2 := circle hab
  by_cases e : p = -K
  · have z : q = 0 := by nlinarith
    refine ⟨1,0,by norm_num,fun u v => ?_⟩
    change p*_+2*q*_*_ = K*_
    rw [e,z]; ring
  let d := √(2*K*(K+p))
  have hd : 0 < d := by
    have h' : 0 < K+p := by
      have h₁ : -K ≤ p := by nlinarith [sq_nonneg q]
      exact by linarith [lt_of_le_of_ne h₁ (Ne.symm e)]
    unfold d; positivity
  have hd' : d^2=2*K*(K+p) := Real.sq_sqrt (by
    have h₁ : -K ≤ p := by nlinarith [sq_nonneg q]
    exact mul_nonneg (by positivity) (by linarith))
  refine ⟨-q/d,(K+p)/d,?_,fun u v => ?_⟩
  · rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity)]
    linear_combination h - hd'
  change p*_+2*q*_*_ = K*_
  field_simp
  linear_combination (-(2*K+p)*u^2+2*q*u*v+(2*K+p)*v^2) * h - K*(v^2-u^2)*hd'

def pair (r t : ℝ) := r • state false 2 1 + t • state true 2 1
def weight := 3*h/8

/-- Two integral identities on the fixed equilateral triangle. -/
def Moments : Prop :=
  (∀ r t, mass (pair r t) = weight*(r^2+t^2)) ∧
  ∀ a b r t, bend a b (pair r t) = weight*quad a b r t

end TriangleSimplicity.Equi
