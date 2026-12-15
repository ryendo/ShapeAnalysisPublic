import TriangleSimplicity.EquiWave

/-! Third roots of unity determine the moments that enter the doublet. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

theorem edge_zero : edge 0 = 1 := by simp [edge,line,ph_zero]
theorem add_edge (m n) : edge (m+n) = edge m * edge n := by
  unfold edge line; rw [← ph_add]; congr 1; push_cast; ring

theorem period (n : ℤ) : edge (3*n) = 1 := by
  rw [edge,line,ph,← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1; unfold k; push_cast; ring

theorem edge_one : edge 1 = -1/2 + (h:ℂ)*Complex.I := by
  have e : edge 1 = ph (π-π/3) := by
    rw [edge,line]; congr 1; unfold k; push_cast; ring
  rw [e]
  apply Complex.ext <;>
    norm_num [ph_re,ph_im,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three,h]

theorem residue_zero {m : ℤ} (hm : m % 3 = 0) : edge m = 1 := by
  convert period (m/3) using 2; omega

theorem residue_one {m : ℤ} (hm : m % 3 = 1) : edge m = -1/2 + (h:ℂ)*Complex.I := by
  rw [show m = 3*(m/3)+1 by omega,add_edge,period,one_mul,edge_one]

theorem residue_two {m : ℤ} (hm : m % 3 = 2) : edge m = -1/2 - (h:ℂ)*Complex.I := by
  have e := residue_one (m := -m) (by omega)
  have s : conj (edge (-m)) = edge m := by
    unfold edge line
    rw [← ph_neg]; congr 1; push_cast; ring
  rw [← s,e,map_add,map_div₀,map_ofNat,map_neg,map_one,map_mul,Complex.conj_I,Complex.conj_ofReal]; ring

theorem area : Z 0 0 = (h:ℂ)/2 := by
  rw [Z,slices (contW 0 0)]
  simp_rw [chart_eq]
  have e (t) : line 0 t = 1 := by simp [line,ph_zero]
  simp_rw [e,one_mul,intervalIntegral.integral_const,Complex.real_smul,mul_one]
  have ha : (∫ t in (0:ℝ)..1, (1:ℝ)-t) = 1/2 := by
    rw [intervalIntegral.integral_sub (g := fun x => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const]
    norm_num
  rw [intervalIntegral.integral_ofReal]
  simp only [sub_zero]
  rw [ha]; push_cast; ring

theorem edge_int {u : ℤ} (hu : u%3=0) : J u = if u=0 then 1 else 0 := by
  split
  · rename_i e; subst u; simp [J,line,ph_zero]
  rename_i e
  exact (mul_eq_zero.mp ((edge_rule u).trans (by rw [residue_zero hu,sub_self]))).resolve_right
    (c_ne e)

theorem off_axis (z : ℂ) {u : ℤ} (hu : u ≠ 0) (e : (z*c u).im = 0) : z.re = 0 := by
  have hk : k ≠ 0 := by unfold k; positivity
  have hn : (u:ℝ) ≠ 0 := by exact_mod_cast hu
  simp [c,Complex.mul_im,Complex.mul_re,hk,hn] at e
  exact e

theorem diff_real (u v : ℤ) (hu : u%3=0) (hv : v%3=0) :
    (Z u v).re = if u=0 ∧ v=0 then h/2 else 0 := by
  split
  · rename_i e; rw [e.1,e.2,area]; norm_num
  rename_i e
  by_cases t : u = 0
  · subst u
    apply off_axis _ (u := v) (by omega)
    rw [side,edge_int hv]
    split <;> norm_num
  apply off_axis _ t
  rw [face,residue_zero hu,edge_int hv,edge_int (u := v-u) (by omega)]
  split <;> split <;> norm_num

end Integral
end TriangleSimplicity.Equi
