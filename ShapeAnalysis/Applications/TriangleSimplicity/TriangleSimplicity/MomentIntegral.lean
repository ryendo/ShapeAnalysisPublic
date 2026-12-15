import TriangleSimplicity.MomentBasis
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open Equi.Integral
def moment (i j : ℕ) : ℝ := h*i.factorial*j.factorial/(i+j+2 : ℕ).factorial

theorem beta (i j : ℕ) :
    (∫ t in (0:ℝ)..1, (1-t)^i*t^j) =
      (i.factorial:ℝ)*j.factorial/(i+j+1 : ℕ).factorial := by
  induction i generalizing j with
  | zero =>
    simp only [pow_zero,one_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),
      one_pow,sub_zero,Nat.zero_add,Nat.factorial_succ,Nat.factorial_zero]
    push_cast
    have := Nat.factorial_pos j
    field_simp
  | succ i ih =>
    have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := fun t => (1-t)^(i+1)) (u' := fun t => -((i:ℝ)+1)*(1-t)^i)
      (v := fun t => t^(j+1)) (v' := fun t => ((j:ℝ)+1)*t^j)
      (by
        intro t _
        convert! (((hasDerivAt_id' t).const_sub 1).fun_pow (i+1)) using 1
        simp; ring)
      (by intro t _; convert! hasDerivAt_pow (j+1) t using 1; simp)
      ((by fun_prop : Continuous (fun t : ℝ => -((i:ℝ)+1)*(1-t)^i)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => ((j:ℝ)+1)*t^j)).intervalIntegrable _ _)
    simp only [sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,mul_zero,sub_zero,
      zero_sub,mul_left_comm ((1-_ : ℝ)^(i+1)) ((j:ℝ)+1),
      mul_assoc (-((i:ℝ)+1)),intervalIntegral.integral_const_mul] at e
    rw [ih] at e
    rw [show i.succ+j+1 = i+(j+1)+1 by omega,Nat.factorial_succ]
    rw [Nat.factorial_succ j] at e
    push_cast at e ⊢
    apply mul_left_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
    rw [e]
    ring

theorem chart_eval (s t : ℝ) (i j) : pow2 i j (chart s t) = s^i*t^j := by
  have hx : u (chart s t) = s := by
    unfold u chart
    rw [point_zero,point_one]
    have := hpos
    field_simp
    ring
  have hy : v (chart s t) = t := by
    unfold v chart
    rw [point_one]
    have := hpos
    field_simp
  rw [pow2,hx,hy]

theorem integrate (i j : ℕ) : (∫ p, pow2 i j p ∂Ω.measure) = moment i j := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,slices (f := fun p => (pow2 i j p : ℂ)) (Complex.continuous_ofReal.comp (smooth i j).continuous)]
  simp_rw [chart_eval,intervalIntegral.integral_ofReal]
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  simp_rw [intervalIntegral.integral_mul_const,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
    div_mul_eq_mul_div,intervalIntegral.integral_div,beta]
  rw [moment,Nat.factorial_succ i,show i+1+j+1 = i+j+2 by omega]
  push_cast
  have := Nat.factorial_pos (i+j+2)
  field_simp

theorem gram (i j k l : ℕ) :
    inner ℝ (m i j) (m k l) = moment (i+k) (j+l) := by
  rw [L2.inner_def,← integrate]
  apply integral_congr_ae
  filter_upwards [value i j,value k l] with p hi hj
  rw [hi,hj,Real.inner_apply]
  simp only [pow2,pow_add]; ring

theorem raise_x (i j : ℕ) :
    ((i:ℝ)+j+3)*moment (i+1) j = ((i:ℝ)+1)*moment i j := by
  rw [moment,moment,Nat.factorial_succ i,
    show i+1+j+2 = (i+j+2)+1 by omega,Nat.factorial_succ (i+j+2)]
  push_cast
  have := Nat.factorial_pos (i+j+2)
  field_simp
  ring

theorem raise_y (i j : ℕ) :
    ((i:ℝ)+j+3)*moment i (j+1) = ((j:ℝ)+1)*moment i j := by
  rw [moment,moment,Nat.factorial_succ j,
    show i+(j+1)+2 = (i+j+2)+1 by omega,Nat.factorial_succ (i+j+2)]
  push_cast
  have := Nat.factorial_pos (i+j+2)
  field_simp
  ring

end TriangleSimplicity.Moments
