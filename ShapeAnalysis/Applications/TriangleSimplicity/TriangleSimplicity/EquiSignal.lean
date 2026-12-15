import TriangleSimplicity.EquiCert

/-! Identify the waves in the finite computation with the weak doublet. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

def d0 (r t : ℝ) : ℂ := ((r:ℂ) - Complex.I*t) * (Complex.I/2)
def d1 (r t : ℝ) : ℂ := d0 r t * Complex.I * k

theorem waves (x : Plane) :
    F 2 1 x = Complex.I/2 * ∑ i, (s0 i:ℂ)*W (Xf i) (Yf i) x := by
  have hj : j = 3*k/(2*h) := by rw [j,k]; ring
  have hAC : M 2 1 (A x) (C x) = W (4) (5) x := by
    rw [M,W]; congr 1
    simp [arg,A,C,z,w,hj]; ring
  have hCA : M 2 1 (C x) (A x) = W (-5) (-4) x := by
    rw [M,W]; congr 1
    simp [arg,A,C,z,w,hj]; ring
  have hBA : M 2 1 (B x) (A x) = W (1) (-4) x := by
    rw [M,W]; congr 1
    simp [arg,A,B,z,w,hj]; ring
  have hAB : M 2 1 (A x) (B x) = W (1) (5) x := by
    rw [M,W]; congr 1
    simp [arg,A,B,z,w,hj]; ring
  have hCB : M 2 1 (C x) (B x) = W (-5) (-1) x := by
    rw [M,W]; congr 1
    simp [arg,B,C,z,w,hj]; ring
  have hBC : M 2 1 (B x) (C x) = W (4) (-1) x := by
    rw [M,W]; congr 1
    simp [arg,B,C,z,w,hj]; ring
  rw [F,D,D,D,hAC,hCA,hBA,hAB,hCB,hBC]
  norm_num [Fin.sum_univ_succ,Xf,Yf,s0]
  ring

theorem signal (r t : ℝ) :
    (fun x => r*mode false 2 1 x+t*mode true 2 1 x) = bundle s0 (d0 r t) := by
  ext x
  change r*(F 2 1 x).re + t*(F 2 1 x).im = _
  have e (a : ℂ) : r*a.re+t*a.im = (((r:ℂ)-Complex.I*t)*a).re := by
    simp [Complex.mul_re]
  rw [e,waves,← mul_assoc,← d0,Finset.mul_sum]
  change Complex.reCLM (∑ i, d0 r t * ((s0 i:ℂ)*W (Xf i) (Yf i) x)) = _
  rw [map_sum,bundle]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm]
  change ((s0 i:ℂ)*(d0 r t * W (Xf i) (Yf i) x)).re = _
  simp [tone,Complex.mul_re]

theorem bundle_diff (r t : ℝ) (x v : Plane) (f : Weights)
    (hv : ∀ i, (s0 i:ℝ)*arg (Xf i) (Yf i) v = (f i:ℝ)*k) :
    fderiv ℝ (bundle s0 (d0 r t)) x v = bundle f (d1 r t) x := by
  let A (i : Fin 6) := packet false (arg (Xf i) (Yf i)) (d0 r t)
  have ha (i) : DifferentiableAt ℝ (A i) x :=
    (smooth_packet ..).differentiable (by simp) _
  have e : bundle s0 (d0 r t) = fun y => ∑ i, (s0 i:ℝ)*A i y := rfl
  rw [e,fderiv_fun_sum (A := fun i y => (s0 i:ℝ)*A i y)
    (fun i _ => (ha i).const_mul _),sum_apply,bundle]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((ha i).hasFDerivAt.const_mul (s0 i:ℝ)).fderiv,smul_apply,smul_eq_mul]
  unfold A
  rw [diff_packet]
  change (s0 i:ℝ) * (_ : ℂ).re = (f i:ℝ) * (_ : ℂ).re
  rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  have he := congrArg Complex.ofReal (hv i)
  push_cast at he ⊢
  unfold W d1
  linear_combination d0 r t*Complex.I*ph (arg (Xf i) (Yf i) x)*he

theorem along_x (r t x) :
    fderiv ℝ (bundle s0 (d0 r t)) x (axis 0) = bundle sx (d1 r t) x := by
  apply bundle_diff; intro i; simp [arg,px,py,axis,sx]; ring

theorem along_y (r t x) :
    2*h*fderiv ℝ (bundle s0 (d0 r t)) x (axis 1) = bundle sy (d1 r t) x := by
  rw [← smul_eq_mul,← map_smul]
  apply bundle_diff; intro i
  simp [arg,px,py,axis,sy]
  have := hpos; field_simp

theorem along_z (r t x) :
    bundle sx (d1 r t) x + bundle sy (d1 r t) x = bundle sz (d1 r t) x := by
  unfold bundle
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sx,sy,sz]; push_cast; ring

end Integral
end TriangleSimplicity.Equi
