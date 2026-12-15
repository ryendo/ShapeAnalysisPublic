import ShapeAnalysis.Numerics.FEM.FanGram
import ShapeAnalysis.Numerics.FEM.MeshData

/-! A fully instantiated hypercircle certificate for the reference centroid fan. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Real
namespace ShapeAnalysis.FEM.Reference

theorem diam_bound {x y : Plane} (hx : x ∈ Triangle.region frame.triangle)
    (hy : y ∈ Triangle.region frame.triangle) : ‖y-x‖ ≤ √18 := by
  obtain ⟨hx0,hx1,hx2⟩ := (coords x).mp hx
  obtain ⟨hy0,hy1,hy2⟩ := (coords y).mp hy
  have h (i : Fin 2) : |y i - x i| ≤ 3 := by
    fin_cases i <;> rw [abs_le] <;> constructor <;> simp <;> linarith
  rw [Real.le_sqrt (norm_nonneg _) (by norm_num),EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simpa only [PiLp.sub_apply,Real.norm_eq_abs, show (18:ℝ) = 3^2+3^2 by norm_num] using
    add_le_add (pow_le_pow_left₀ (abs_nonneg _) (h 0) 2) (pow_le_pow_left₀ (abs_nonneg _) (h 1) 2)

namespace Fan
open ShapeAnalysis.FEM.Frame

theorem width : (frame.cells center).Width (√18) := by
  have sub (i : Fin 3) : (frame.element center i).hull ⊆ frame.hull := by
    conv_rhs => rw [← frame.cover center]
    exact subset_iUnion (fun j => (frame.element center j).hull) i
  intro i x hx y hy
  exact diam_bound (interior_mono (sub i) hx) (interior_mono (sub i) hy)

theorem approximate (w : zeroGraph domain) : ∃ z,
    ‖valueZero _ w - frame.load center z‖^2 ≤ 18 * ‖gradZero _ w‖^2 := by
  simpa only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 18)] using
    (frame.cells center).data width (frame.represents center) w

def reconstruction : V.Reconstruction 3 18 where
  load := frame.load center
  flux := frame.flux
  trial := trial
  data := approximate
  balance := frame.balance center

theorem correction (z : CellData) :
    ‖reconstruction.defect z‖^2 ≤ (1/6:ℝ) * ‖reconstruction.load z‖^2 :=
  reconstruction.of_psd M G load_gram defect_gram psd z

theorem residual : V.ErrorBound (√(18+1/6)) :=
  reconstruction.error (by norm_num) (by norm_num) correction

/-- The fully local certificate is deliberately coarse on three long elements. -/
theorem enclosure : Triangle.eigenvalue frame.triangle 1 ∈ Icc (24/439) 8 := by
  have hA : frame.quotient = ((8:ℚ):ℝ) := by norm_num [quotient]
  obtain ⟨hl,hu⟩ := frame.counts
  rw [hA] at hl hu
  have h := reconstruction.enclosure (by norm_num) (by norm_num) correction 0 ⟨8,8⟩
    (by norm_num) hl.le hu.le
  norm_num at h
  exact h

end Fan
end ShapeAnalysis.FEM.Reference
