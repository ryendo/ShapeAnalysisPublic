import ShapeAnalysis.Schrodinger.Coulomb
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Hardy's inequality and the change in Coulomb attraction under displacement
of a nucleus. The regularity conditions below are independent of nuclear geometry. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger

def inverseSquare (a : Space) (u : Space → ℝ) (x : Space) := u x ^ 2 / ‖x-a‖^2
def hflux (v : ℝ → ℝ) (r : ℝ) := r * v r ^ 2

structure HardyAt (a : Space) (u : Space → ℝ) : Prop extends RegularAt a u where
  square : Integrable (inverseSquare a u)
  radial : ∀ w, IntegrableOn (deriv (hflux (ray a u w))) (Ioi 0)
  limit : ∀ w, Tendsto (hflux (ray a u w)) atTop (𝓝 0)

variable {a b : Space} {u : Space → ℝ}

private theorem HardyAt.zero (h : HardyAt a u) (w : Direction) :
    ∫ r in Ioi (0 : ℝ), deriv (hflux (ray a u w)) r = 0 := by
  have hcont : ContinuousAt (ray a u w) 0 := by
    have ha : ContinuousAt u ((0 : ℝ) • (w : Space) + a) := by simpa using h.cont
    exact ha.comp (f := fun r : ℝ => r • (w : Space) + a) (by fun_prop)
  have hd (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : DifferentiableAt ℝ (hflux (ray a u w)) r := by
    have hn : r • (w : Space) + a ≠ a := by
      simp [(mem_Ioi.mp hr).ne',norm_ne_zero_iff.mp (by simp : ‖(w : Space)‖ ≠ 0)]
    have hu : DifferentiableAt ℝ (ray a u w) r :=
      (h.diff _ hn).comp r (f := fun s : ℝ => s • (w : Space) + a) (by fun_prop)
    unfold hflux
    fun_prop
  have hc : ContinuousWithinAt (hflux (ray a u w)) (Ici 0) 0 :=
    (show ContinuousAt (fun r : ℝ => r * ray a u w r ^ 2) 0 by fun_prop).continuousWithinAt
  simpa [hflux] using integral_Ioi_of_hasDerivAt_of_tendsto hc
    (fun r hr => (hd r hr).hasDerivAt) (h.radial w) (h.limit w)

private theorem HardyAt.ray_bound (h : HardyAt a u) (w : Direction) (r : ℝ) (hr : 0 < r) :
    -2 * deriv (hflux (ray a u w)) r ≤
      r^2 * (4 * kin u (r • (w : Space) + a) - inverseSquare a u (r • (w : Space) + a)) := by
  let x := r • (w : Space) + a
  have hx : ‖x-a‖ = r := by simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hd := (h.diff x (by intro he; rw [he, sub_self, norm_zero] at hx; exact hr.ne hx)).hasFDerivAt
  have hs : HasDerivAt (fun t : ℝ => t • (w : Space) + a) (w : Space) r := by
    simpa using ((hasDerivAt_id' r).smul_const (w : Space)).add_const a
  have hu : HasDerivAt (ray a u w) (fderiv ℝ u x w) r := hd.comp_hasDerivAt r hs
  rw [show deriv (hflux (ray a u w)) r = _ from ((hasDerivAt_id' r).mul (hu.pow 2)).deriv]
  have hb := (fderiv ℝ u x).le_opNorm (w : Space)
  rw [unit_norm, mul_one, Real.norm_eq_abs] at hb
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hb'
  simp only [Pi.pow_apply, kin, inverseSquare, ray, ← show x = r • (w : Space) + a from rfl, hx,
    Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hb'),
    sq_nonneg (2*r*fderiv ℝ u x w + u x)]

theorem hardy (h : HardyAt a u) (hk : Integrable (kin u)) :
    (∫ x, inverseSquare a u x) ≤ 4 * ∫ x, kin u x := by
  let f := fun x => 4 * kin u x - inverseSquare a u x
  have hi : Integrable f := (hk.const_mul _).sub h.square
  have h0 : 0 ≤ ∫ x, f x := by
    rw [polar a f hi]
    apply integral_nonneg
    intro w
    let g := fun r : ℝ => r^2 * f (r • (w : Space) + a)
    change 0 ≤ ∫ r in Ioi (0 : ℝ), g r
    by_cases hg : IntegrableOn g (Ioi 0)
    · have hh := integral_mono_ae ((h.radial w).const_mul (-2)) hg
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => h.ray_bound w r hr))
      rw [integral_const_mul,h.zero,mul_zero] at hh
      exact hh
    · rw [integral_undef hg]
  unfold f at h0
  rwa [integral_sub (hk.const_mul _) h.square,integral_const_mul,sub_nonneg] at h0

theorem shifted_attraction (ha : HardyAt a u) (hb : HardyAt b u)
    (pa : Integrable (attraction a u)) (pb : Integrable (attraction b u))
    (hk : Integrable (kin u)) :
    (∫ x, attraction a u x) - (∫ x, attraction b u x) ≤
      4 * ‖a-b‖ * (∫ x, kin u x) := by
  have h : (∫ x, attraction a u x - attraction b u x) ≤
      ∫ x, ‖a-b‖ / 2 * (inverseSquare a u x + inverseSquare b u x) := by
    apply integral_mono_ae (pa.sub pb) ((ha.square.add hb.square).const_mul _)
    filter_upwards [show ∀ᵐ x : Space, x ≠ a from by simp [ae_iff],
      show ∀ᵐ x : Space, x ≠ b from by simp [ae_iff]] with x hx hy
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hq := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have ht : ‖x-b‖ ≤ ‖x-a‖ + ‖a-b‖ := norm_sub_le_norm_sub_add_norm_sub x a b
    simp only [Pi.sub_apply,Pi.add_apply,attraction,inverseSquare]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (u x)) (mul_nonneg hp.le hq.le))
      (sub_nonneg.mpr ht), mul_nonneg (mul_nonneg (norm_nonneg (a-b)) (sq_nonneg (u x)))
        (sq_nonneg (‖x-a‖ - ‖x-b‖))]
  rw [integral_sub pa pb,integral_const_mul,integral_add ha.square hb.square] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hardy ha hk) (hardy hb hk))
    (by positivity : 0 ≤ ‖a-b‖ / 2)).trans_eq (by ring))

end ShapeAnalysis.Schrodinger
