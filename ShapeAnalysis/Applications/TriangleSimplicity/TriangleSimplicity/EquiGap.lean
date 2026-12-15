import TriangleSimplicity.EquiBridge

/-! The full near-equilateral sector, with no input enclosures. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral
theorem cancel : 2*k^2 ≠ 0 := by unfold k; positivity

theorem mass_identity (r t : ℝ) : Collapse.mass (Equi.pair r t) = weight*(r^2+t^2) := by
  rw [mass_eq,sq]
  apply mul_left_cancel₀ cancel
  rw [sq_bundle,check_s0.1,check_s0.2.1,check_s0.2.2]
  norm_num [eval,d0,weight,Complex.mul_re,Complex.mul_im]
  ring

def squareEval (r t : ℝ) (u v n : ℚ) :=
  h*((r^2-t^2)*u/8+r*t*h*v/4+(r^2+t^2)*k^2*n/16)

theorem deriv_identity (r t : ℝ) (w) :
    sq w (d1 r t) = squareEval r t (mat w R) (mat w S) (mat w diag) := by
  unfold sq
  apply mul_left_cancel₀ cancel
  rw [sq_bundle]
  norm_num [eval,d1,d0,squareEval,Complex.mul_re,Complex.mul_im]
  ring

theorem tilt_identity (a b r t : ℝ) : bend a b (Equi.pair r t) = weight*quad a b r t := by
  rw [bend_eq_mix,deriv_identity,deriv_identity,deriv_identity,
      check_sx.1,check_sx.2.1,check_sx.2.2,check_sy.1,check_sy.2.1,check_sy.2.2,
      check_sz.1,check_sz.2.1,check_sz.2.2,weight,quad,diagX,diagY,
      show √3 = 2*h by unfold h; ring]
  unfold mix squareEval
  push_cast
  ring_nf
  rw [show h^3 = 3/4*h by rw [pow_succ,hsq]]
  ring

end Integral

theorem moments : Moments := ⟨Integral.mass_identity,Integral.tilt_identity⟩

theorem simple_near {T : Triangle} {x y : ℝ} (c : Chart T x y) (hs : 1.478 ≤ y/x) :
    SimpleSecond T := near moments c hs

theorem margin {T : Triangle} {x y : ℝ} (c : Chart T x y) (hs : 1.478 ≤ y/x) :
    0 < 2*Doublet.scale x y*Doublet.strain x y ∧
    2*Doublet.scale x y*Doublet.strain x y ≤ eigenvalue T 3 - eigenvalue T 2 := by
  obtain ⟨hm,hp,hh⟩ := Doublet.geometry c hs
  obtain ⟨F⟩ := frame moments c.toAtApex c.height hp
  exact ⟨by positivity,by linarith only [F.wide_gap hm hp hh]⟩

end TriangleSimplicity.Equi
