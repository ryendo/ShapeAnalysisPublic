import TriangleSimplicity.EquiRoots

/-! Rational coefficients of the complex sum-frequency integral. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

def denom (u v : ℤ) : ℚ := (u:ℚ)*v*(v-u)
def U (u v : ℤ) := (-3/2) * ((v:ℚ)-u) / denom u v
def V (u v : ℤ) := ((v:ℚ)-u-2*v) / denom u v

theorem identity (u v : ℤ) :
    Z u v * (k:ℂ)^2 * ((u:ℂ)*v*(v-u)) =
      (h:ℂ) * ((edge v - 1)*(v-u) - (edge v - edge u)*v) := by
  have e : edge u * edge (v-u) = edge v := by rw [← add_edge,add_sub_cancel]
  have a := face u v
  have b := edge_rule (v-u)
  have d := edge_rule v
  unfold c at a b d
  push_cast at b
  linear_combination - (k:ℂ)*Complex.I*v*(v-u)*a - (h:ℂ)*v*edge u*b +
    (h:ℂ)*(v-u)*d - (h:ℂ)*v*e +
    Z u v*(k:ℂ)^2*u*v*(v-u)*Complex.I_sq

theorem plus (u v : ℤ) (hu : u%3=2) (hv : v%3=1) :
    Z u v * (k:ℂ)^2 = (h:ℂ) * (↑(U u v) + ↑(V u v)*h*Complex.I) := by
  have h₁ : (u:ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have h₂ : (v:ℂ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have h₃ : (v:ℂ)-u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show v ≠ u by omega))
  have hd := mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  apply mul_right_cancel₀ hd
  rw [identity,residue_two hu,residue_one hv,U,V,denom]
  push_cast
  field_simp
  ring

end Integral
end TriangleSimplicity.Equi
