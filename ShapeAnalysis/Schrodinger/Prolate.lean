import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Axisymmetric prolate spheroidal form for the hydrogen molecular ion.
x = ξ - 1, y = η. Both distances are scaled by half the internuclear
distance. The measure below omits the Jacobian, which appears in mass.
The electron energy has kinetic prefactor 1/2 in atomic units. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Prolate

abbrev Plane := ℝ × ℝ
abbrev State := Plane → ℝ
def μ : Measure Plane :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-1 : ℝ) 1))
def X (x : ℝ) := x^2 + 2*x
def Y (y : ℝ) := 1-y^2
def mass (u : State) (s : Plane) := (X s.1 + Y s.2) * u s ^ 2
def potential (u : State) (s : Plane) := (s.1+1) * u s ^ 2
def dx (u : State) (s : Plane) := deriv (fun t => u (t,s.2)) s.1
def dy (u : State) (s : Plane) := deriv (fun t => u (s.1,t)) s.2
def kinetic (u : State) (s : Plane) := X s.1 * dx u s ^ 2 + Y s.2 * dy u s ^ 2
def fx (u : State) (s : Plane) :=
  2 * potential u s + 2 * X s.1 * u s * dx u s
def fy (u : State) (s : Plane) :=
  (1-3*s.2^2) * u s ^ 2 + 2 * s.2 * Y s.2 * u s * dy u s

def M (u : State) := ∫ s, mass u s ∂μ
def K (u : State) := ∫ s, kinetic u s ∂μ
def A (u : State) := ∫ s, potential u s ∂μ

structure Domain (u : State) : Prop where
  rx : ∀ y, Differentiable ℝ (fun x => u (x,y))
  ry : ∀ x, Differentiable ℝ (fun y => u (x,y))
  decay : ∀ y, Tendsto (fun x => X x * u (x,y) ^ 2) atTop (𝓝 0)
  m : Integrable (mass u) μ
  k : Integrable (kinetic u) μ
  a : Integrable (potential u) μ
  ix : Integrable (fx u) μ
  iy : Integrable (fy u) μ
  pos : 0 < M u

variable {u : State}

theorem x_flux (h : Domain u) : (∫ s, fx u s ∂μ) = 0 := by
  rw [μ, integral_prod_symm _ h.ix]
  apply integral_eq_zero_of_ae
  filter_upwards [h.ix.prod_left_ae] with y hy
  have hd (x : ℝ) : HasDerivAt (fun t => X t * u (t,y)^2) (fx u (x,y)) x := by
    have ht := (((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).const_mul 2)).mul
      (((h.rx y x).hasDerivAt).pow 2)
    convert ht using 1 <;> try rfl
    simp only [fx, potential, dx, X, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, Pi.add_apply]
    ring
  simpa [X] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun t => fx u (t,y)) (fun x _ => hd x) hy (h.decay y)

theorem y_flux (h : Domain u) : (∫ s, fy u s ∂μ) = 0 := by
  rw [μ, integral_prod _ h.iy]
  apply integral_eq_zero_of_ae
  filter_upwards [h.iy.prod_right_ae] with x hx
  have hd (y : ℝ) : HasDerivAt (fun t => t * Y t * u (x,t)^2) (fy u (x,y)) y := by
    have ht := ((hasDerivAt_id' y).mul (((hasDerivAt_id' y).pow 2).const_sub 1)).mul
      (((h.ry x y).hasDerivAt).pow 2)
    convert ht using 1 <;> try rfl
    simp only [fy, dy, Y, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, Pi.mul_apply]
    ring
  have le : (-1 : ℝ) ≤ 1 := by norm_num
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => fy u (x,t)) le (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => hd t) ((intervalIntegrable_iff_integrableOn_Ioc_of_le le).mpr hx)
  rw [intervalIntegral.integral_of_le le] at hh
  simpa [Y] using hh

/-- Complete squares in the two coordinate derivatives independently.
Balancing the remaining mass coefficients removes the angular dependence. -/
theorem squares (u : State) (s : Plane) (hs : s ∈ Ioi (0:ℝ) ×ˢ Ioc (-1:ℝ) 1)
    (p q : ℝ) (hq : 0 ≤ q) (bal : p^2 = q^2+2*q) :
    4*(p+q) * potential u s ≤
      2*kinetic u s + (2*p^2+2*q)*mass u s + 2*p*fx u s - 2*q*fy u s := by
  have hx : 0 ≤ X s.1 := by have : 0 < s.1 := hs.1; unfold X; positivity
  have hy : 0 ≤ Y s.2 := by
    have h1 : -1 < s.2 := hs.2.1
    have h2 : s.2 ≤ 1 := hs.2.2
    unfold Y
    nlinarith
  have hx' := mul_nonneg hx (sq_nonneg (dx u s + p*u s))
  have hy' := mul_nonneg hy (sq_nonneg (dy u s - q*s.2*u s))
  have hc := sq_nonneg (q*Y s.2*u s)
  have hd := mul_nonneg hq (sq_nonneg (s.1*u s))
  unfold kinetic mass fx fy potential
  unfold X Y at *
  linear_combination 2*hx' + 2*hy' + 2*hc + 2*hd - 2*(1-s.2^2)*u s^2*bal

theorem integrated (h : Domain u) (p q : ℝ) (hq : 0 ≤ q) (bal : p^2 = q^2+2*q) :
    4*(p+q)*A u ≤ 2*K u + (2*p^2+2*q)*M u := by
  have hv : ∀ᵐ s ∂μ, s ∈ Ioi (0:ℝ) ×ˢ Ioc (-1:ℝ) 1 := by
    rw [μ, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)
  have hb := integral_mono_ae (h.a.const_mul (4*(p+q)))
    ((((h.k.const_mul 2).add (h.m.const_mul (2*p^2+2*q))).add
      (h.ix.const_mul (2*p))).sub (h.iy.const_mul (2*q)))
    (hv.mono fun s hs => squares u s hs p q hq bal)
  simp only [integral_sub' (((h.k.const_mul 2).add (h.m.const_mul (2*p^2+2*q))).add
    (h.ix.const_mul (2*p))) (h.iy.const_mul (2*q)),
    integral_add' ((h.k.const_mul 2).add (h.m.const_mul (2*p^2+2*q))) (h.ix.const_mul (2*p)),
    integral_add' (h.k.const_mul 2) (h.m.const_mul (2*p^2+2*q)),
    integral_const_mul, x_flux h, y_flux h, mul_zero, add_zero, sub_zero] at hb
  exact hb

end ShapeAnalysis.Schrodinger.Prolate
