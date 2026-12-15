import ShapeAnalysis.Numerics.FEM.Reference
import ShapeAnalysis.Numerics.FEM.Flux
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Unconditional interval on the centred right isosceles triangle. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Set
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference

abbrev domain := Triangle.domain frame.triangle

def side (i : Fin 2) (x : Plane) : ℝ := 1 + x i
def hyp (x : Plane) : ℝ := 1 - (x 0 + x 1)

theorem positive (x : Plane) (hx : x ∈ (domain.carrier : Set Plane)) :
    0 < side 0 x ∧ 0 < side 1 x ∧ 0 < hyp x := by
  obtain ⟨h₀,h₁,h₂⟩ := (coords x).mp hx
  unfold side hyp
  exact ⟨by linarith, by linarith, by linarith⟩

theorem side_pos (i : Fin 2) (x : Plane) (hx : x ∈ (domain.carrier : Set Plane)) :
    0 < side i x := by
  fin_cases i
  · exact (positive x hx).1
  · exact (positive x hx).2.1

/-- Components of the logarithmic gradient of the positive cubic
(1+x)(1+y)(1-x-y) in the open triangle. -/
def flux (i : Fin 2) : Flux domain (axis i) where
  field x := (side i x)⁻¹ - (hyp x)⁻¹
  diff x := -(side i x ^ 2)⁻¹ - (hyp x ^ 2)⁻¹
  smooth x hx := by
    have ha : ContDiff ℝ ∞ (side i) := contDiff_const.add (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
    have hc : ContDiff ℝ ∞ hyp := contDiff_const.sub (px.contDiff.add py.contDiff)
    exact (ha.contDiffAt.inv (side_pos i x hx).ne').sub
      (hc.contDiffAt.inv (positive x hx).2.2.ne')
  direction x hx := by
    have ha : HasFDerivAt (side i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.const_add _
    have hc : HasFDerivAt hyp (-(px+py)) x :=
      (px.hasFDerivAt.add py.hasFDerivAt).const_sub _
    have hd := ((hasDerivAt_inv (side_pos i x hx).ne').comp_hasFDerivAt x ha).sub
      ((hasDerivAt_inv (positive x hx).2.2.ne').comp_hasFDerivAt x hc)
    rw [show fderiv ℝ (fun y => (side i y)⁻¹ - (hyp y)⁻¹) x = _ from hd.fderiv]
    fin_cases i <;> simp [px, py, axis]

private theorem algebra {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : a+b+c=3) :
    32/9 ≤ (-(-(a^2)⁻¹ - (c^2)⁻¹) - (a⁻¹ - c⁻¹)^2) +
      (-(-(b^2)⁻¹ - (c^2)⁻¹) - (b⁻¹ - c⁻¹)^2) := by
  have h1 : (a+b)*c ≤ 9/4 := by nlinarith [sq_nonneg (a+b-c), congrArg (fun x : ℝ => x^2) ht]
  have h2 : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  calc
    _ ≤ 8 / ((a+b)*c) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ 2*(a+b)/(a*b*c) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h2 hc.le]
    _ = _ := by field_simp; ring

theorem coercive (u : zeroGraph domain) :
    (32/9:ℝ) * ‖valueZero _ u‖^2 ≤ ‖gradZero _ u‖^2 := by
  refine lower_of_flux (flux 0) (flux 1) norm_proj ?_ u
  intro x hx
  obtain ⟨ha,hb,hc⟩ := positive x hx
  exact algebra ha hb hc (by unfold side hyp; ring)

theorem lower : 32/9 ≤ Triangle.eigenvalue frame.triangle 1 := by
  obtain ⟨u, hu, _⟩ := SpecGeo.exists_oriented domain 0
  have h := coercive u
  rw [hu.unit, one_pow, mul_one, hu.energy] at h
  exact h

theorem error_bound (w : zeroGraph domain) :
    ‖valueZero _ w‖ ≤ Real.sqrt (9/32) * ‖gradZero _ w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [coercive w]

theorem ritz_enclosure :
    Indexed.RankedEigenvalue frame.pencil.A frame.pencil.B 0 ⟨8,8⟩ ∧
    Triangle.eigenvalue frame.triangle 1 ∈ Icc (32/13) 8 := by
  have h := frame.certified (q := 8) (by norm_num [quotient]) center error_bound
  rw [Real.sq_sqrt (by norm_num)] at h
  norm_num at h
  exact h

theorem enclosure :
    Triangle.eigenvalue frame.triangle 1 ∈ Icc (32/9) 8 := ⟨lower, ritz_enclosure.2.2⟩

end ShapeAnalysis.FEM.Reference
