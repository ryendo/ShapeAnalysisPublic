import TriangleSimplicity.EquiGram

/-! Integrating a real sum of waves using three rational quadratic forms. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

abbrev Weights := Fin 6 → ℤ
def bundle (w : Weights) (d : ℂ) (r : Plane) := ∑ i, (w i:ℝ)*tone d i r
def mat (w : Weights) (D : Fin 6 → Fin 6 → ℚ) := ∑ i, ∑ j, (w i:ℚ)*w j*D i j

theorem cont_bundle (w d) : Continuous (bundle w d) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (ct _ _)

theorem sq_bundle (w : Weights) (d : ℂ) :
    (2*k^2)*(∫ r, bundle w d r ^ 2 ∂Ω.measure) =
      eval d (mat w R) (mat w S) (mat w diag) := by
  let g (i j : Fin 6) (r : Plane) := (w i:ℝ)*w j*(tone d i r*tone d j r)
  have hg (i j) : Integrable (g i j) Ω.measure :=
    int_cont Ω (continuous_const.mul ((ct _ _).mul (ct _ _)))
  have e (r) : bundle w d r ^ 2 = ∑ i, ∑ j, g i j r := by
    rw [bundle,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g; ring
  simp_rw [e]
  have hi (i) : Integrable (fun r => ∑ j, g i j r) Ω.measure :=
    integrable_finsetSum _ (fun _ _ => hg _ _)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i) : (∫ r, ∑ j, g i j r ∂Ω.measure) = ∑ j, ∫ r, g i j r ∂Ω.measure :=
    integral_finsetSum _ (fun j _ => hg i j)
  simp_rw [he]
  unfold eval mat
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [integral_const_mul,mul_left_comm,gram]
  unfold eval; ring

def s0 : Weights := ![1,-1,1,-1,1,-1]
def sx : Weights := fun i => s0 i * Xf i
def sy : Weights := fun i => s0 i * (2*Yf i-Xf i)
def sz : Weights := fun i => s0 i * (2*Yf i)

end Integral
end TriangleSimplicity.Equi
