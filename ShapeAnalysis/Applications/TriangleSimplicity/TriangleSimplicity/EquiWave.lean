import TriangleSimplicity.EquiIntegral

/-! A plane wave integral by two applications of the fundamental theorem. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

def arg (u v : ℤ) : Form :=
  (k*u) • px + (k*(2*v-u)/(2*h)) • py

def W (u v : ℤ) (r : Plane) := ph (arg u v r)
def Z (u v : ℤ) := ∫ r, W u v r ∂Ω.measure
def line (u : ℤ) (s : ℝ) := ph (k*u*s)
def J (u : ℤ) := ∫ s in (0:ℝ)..1, line u s
def edge (u : ℤ) := line u 1
def c (u : ℤ) : ℂ := k * (u:ℂ) * Complex.I

theorem contW (u v) : Continuous (W u v) := ph_smooth.continuous.comp (arg u v).continuous
theorem cont (u) : Continuous (line u) := ph_smooth.continuous.comp (continuous_const.mul continuous_id)
theorem c_ne {u} (hu : u ≠ 0) : c u ≠ 0 := by
  have hk : k ≠ 0 := by unfold k; positivity
  unfold c
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) (by exact_mod_cast hu))
    Complex.I_ne_zero

theorem chart_eq (u v : ℤ) (s t : ℝ) : W u v (chart s t) = line u s * line v t := by
  rw [W,line,line,← ph_add]
  congr 1
  change k*u*(t/2+s) + k*(2*v-u)/(2*h)*(h*t) = _
  have := hpos; field_simp; ring

theorem derivative (u : ℤ) (s : ℝ) : HasDerivAt (line u) (line u s * c u) s := by
  have ht := ((((hasDerivAt_id' s).const_mul (k*(u:ℝ))).ofReal_comp).mul_const Complex.I).cexp
  unfold line ph
  simpa only [line,c,ph,mul_one,Complex.ofReal_mul,Complex.ofReal_intCast] using ht

theorem primitive (u : ℤ) (s : ℝ) :
    (∫ t in (0:ℝ)..s, line u t) * c u = line u s - 1 := by
  rw [← intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivative u t) (((cont u).mul continuous_const).intervalIntegrable _ _)]
  simp [line,ph_zero]

theorem edge_rule (u) : J u * c u = edge u - 1 := primitive u 1

theorem face (u v : ℤ) :
    Z u v * c u = (h:ℂ) * (edge u * J (v-u) - J v) := by
  rw [Z,slices (contW u v),mul_assoc,← intervalIntegral.integral_mul_const,J,J,
    ← intervalIntegral.integral_const_mul (edge u),← intervalIntegral.integral_sub (f := fun x => edge u * line (v-u) x) (g := line v)
      ((continuous_const.mul (cont _)).intervalIntegrable _ _)
      ((cont _).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp_rw [chart_eq]
  rw [intervalIntegral.integral_mul_const,mul_right_comm,primitive,sub_mul,one_mul]
  congr 1
  simp only [edge,line,← ph_add]
  congr 1; push_cast; ring

theorem side (v : ℤ) : Z 0 v * c v = (h:ℂ) * (J v - 1) := by
  have e (t : ℝ) : (∫ s in (0:ℝ)..(1-t), W 0 v (chart s t)) =
      ((1:ℂ)-t) * line v t := by
    simp_rw [chart_eq]
    have z (s) : line 0 s = 1 := by simp [line,ph_zero]
    simp [z,intervalIntegral.integral_const,Complex.real_smul]
  let g := fun t : ℝ => ((1:ℂ)-t)*line v t
  have hg : Continuous g := (continuous_const.sub Complex.continuous_ofReal).mul (cont _)
  have hd (t) : HasDerivAt g (g t*c v - line v t) t := by
    have he := (((hasDerivAt_id' t).ofReal_comp.const_sub (1:ℂ)).mul (derivative v t))
    convert he using 1 <;> try rfl
    unfold g; push_cast; ring
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) (((hg.mul continuous_const).sub (cont _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (f := fun x => g x * c v) (g := line v) ((hg.mul continuous_const).intervalIntegrable _ _)
    ((cont _).intervalIntegrable _ _),intervalIntegral.integral_mul_const] at ha
  have z : g 0 = 1 := by simp [g,line,ph_zero]
  have o : g 1 = 0 := by simp [g]
  rw [z,o] at ha
  rw [Z,slices (contW 0 v),mul_assoc]
  simp_rw [e]
  congr 1
  change (∫ t in (0:ℝ)..1, g t) * c v = _
  unfold J
  linear_combination ha

end Integral
end TriangleSimplicity.Equi
