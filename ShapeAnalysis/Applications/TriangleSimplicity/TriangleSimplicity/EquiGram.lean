import TriangleSimplicity.EquiKernel

/-! An entry of the real Gram matrix of the six waves. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

def Xf : Fin 6 → ℤ := ![4,-5,1,1,-5,4]
def Yf : Fin 6 → ℤ := ![5,-4,-4,5,-1,-1]

theorem modX (i) : Xf i % 3 = 1 := by revert i; decide
theorem modY (i) : Yf i % 3 = 2 := by revert i; decide

def tone (d : ℂ) (i : Fin 6) (r : Plane) := (d * W (Xf i) (Yf i) r).re
theorem ct (d i) : Continuous (tone d i) :=
  Complex.continuous_re.comp (continuous_const.mul (contW _ _))

theorem add_W (u v s t) (r) : W u v r * W s t r = W (u+s) (v+t) r := by
  rw [W,W,W,← ph_add]
  congr 1; simp [arg]; ring
theorem sub_W (u v s t) (r) : W u v r * conj (W s t r) = W (u-s) (v-t) r := by
  rw [W,W,W,← ph_neg,← ph_add]
  congr 1; simp [arg]; ring

theorem cross (d : ℂ) (i j : Fin 6) :
    2*(∫ r, tone d i r * tone d j r ∂Ω.measure) =
      (d*d*Z (Xf i+Xf j) (Yf i+Yf j) +
        d*conj d*Z (Xf i-Xf j) (Yf i-Yf j)).re := by
  let f (r) := d*d*W (Xf i+Xf j) (Yf i+Yf j) r
  let g (r) := d*conj d*W (Xf i-Xf j) (Yf i-Yf j) r
  have hf : Integrable f Ω.measure := continuous_int (continuous_const.mul (contW _ _))
  have hg : Integrable g Ω.measure := continuous_int (continuous_const.mul (contW _ _))
  have e (z w : ℂ) : 2*(z.re*w.re) = (z*w + z*conj w).re := by
    simp [Complex.mul_re]; ring
  have a (r) : 2*(tone d i r*tone d j r) = Complex.reCLM ((f+g) r) := by
    rw [tone,tone,e,map_mul,Pi.add_apply]
    change _ = (f r + g r).re
    apply congrArg Complex.re
    unfold f g
    rw [← add_W,← sub_W]; ring
  rw [← integral_const_mul]
  simp_rw [a]
  rw [Complex.reCLM.integral_comp_comm (hf.add hg)]
  simp only [Pi.add_apply]
  rw [integral_add hf hg]
  unfold f g
  rw [integral_const_mul,integral_const_mul]
  rfl

def R (i j : Fin 6) := U (Xf i+Xf j) (Yf i+Yf j)
def S (i j : Fin 6) := V (Xf i+Xf j) (Yf i+Yf j)
def diag (i j : Fin 6) : ℚ := if Xf i-Xf j=0 ∧ Yf i-Yf j=0 then 1 else 0

def eval (d : ℂ) (x y z : ℚ) : ℝ :=
  h*((d.re^2-d.im^2)*x - 2*d.re*d.im*h*y + (d.re^2+d.im^2)*k^2/2*z)

theorem gram (d : ℂ) (i j : Fin 6) :
    (2*k^2)*(∫ r, tone d i r*tone d j r ∂Ω.measure) = eval d (R i j) (S i j) (diag i j) := by
  have xi := modX i
  have xj := modX j
  have yi := modY i
  have yj := modY j
  have ha := plus (Xf i+Xf j) (Yf i+Yf j) (by omega) (by omega)
  have hb := diff_real (Xf i-Xf j) (Yf i-Yf j) (by omega) (by omega)
  have e (z : ℂ) : k^2 * z.re = (z * (k:ℂ)^2).re := by
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]; ring
  rw [mul_comm 2, mul_assoc,cross,e,add_mul,mul_assoc (d*d),ha,Complex.mul_conj]
  simp only [eval,R,S,diag,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.ratCast_re,Complex.ratCast_im,Complex.normSq_apply,hb,← Complex.ofReal_pow]
  split <;> norm_num <;> ring

end Integral
end TriangleSimplicity.Equi
