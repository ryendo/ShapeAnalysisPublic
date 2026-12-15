import ShapeAnalysis.Spectrum.PositiveMode
import ShapeAnalysis.Numerics.FEM.Quartic
import Mathlib.Analysis.Real.Pi.Bounds

/-! A closed-form benchmark on the reference triangle. -/
noncomputable section
open Set Real SpectralGeometry
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Sine

def k := π/3
def t (i : Fin 2) (x : Plane) := k * side i x
def s (i : Fin 2) (x : Plane) := sin (t i x)
def c (i : Fin 2) (x : Plane) := cos (t i x)
def p (x : Plane) := s 0 x * s 1 x * (c 0 x + c 1 x)

theorem inside {x} (hx : x ∈ (domain.carrier : Set Plane)) :
    0 < t 0 x ∧ 0 < t 1 x ∧ t 0 x + t 1 x < π := by
  obtain ⟨ha,hb,hc⟩ := positive x hx
  have he : side 0 x + side 1 x < 3 := by unfold side hyp at *; linarith
  have hk : 0 < k := div_pos pi_pos (by norm_num)
  exact ⟨mul_pos hk ha, mul_pos hk hb, by
    rw [t,t,← mul_add]
    exact (mul_lt_mul_of_pos_left he hk).trans_eq (by unfold k; ring)⟩

theorem pos (x) (hx : x ∈ (domain.carrier : Set Plane)) : 0 < p x := by
  obtain ⟨ha,hb,hc⟩ := inside hx
  have h : cos (π-t 1 x) < cos (t 0 x) := strictAntiOn_cos
    ⟨ha.le,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  rw [cos_pi_sub] at h
  exact mul_pos (mul_pos (sin_pos_of_pos_of_lt_pi ha (by linarith))
    (sin_pos_of_pos_of_lt_pi hb (by linarith))) (by unfold c; linarith)

theorem boundary (x) (hx : x ∈ frontier (domain.carrier : Set Plane)) : p x = 0 := by
  rcases Quartic.on_boundary x hx with h|h|h
  · change side 0 x = 0 at h
    simp [p, s, t, h]
  · change side 1 x = 0 at h
    simp [p, s, t, h]
  · change 3-side 0 x-side 1 x = 0 at h
    have e : t 1 x = π - t 0 x := by unfold t k; linarith only [congrArg (π * ·) h]
    simp [p,c,e,cos_pi_sub]

def D (i : Fin 2) (x : Plane) :=
  k * c i x * s (1-i) x * (c 0 x + c 1 x) - k * s 0 x * s 1 x * s i x

private theorem angle_deriv (i : Fin 2) (x) :
    HasFDerivAt (t i) (k • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) x :=
  (((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt).const_add 1).const_mul k

theorem first_deriv (i : Fin 2) (x) : fderiv ℝ p x (axis i) = D i x := by
  have h := ((angle_deriv 0 x).sin.mul (angle_deriv 1 x).sin).mul
    ((angle_deriv 0 x).cos.add (angle_deriv 1 x).cos)
  rw [show fderiv ℝ p x = _ from h.fderiv]
  fin_cases i <;> simp [D,s,c,axis] <;> ring

theorem second_deriv (i : Fin 2) (x) :
    fderiv ℝ (D i) x (axis i) = -k^2 * s 0 x * s 1 x * (4*c i x + c (1-i) x) := by
  have h := ((((angle_deriv i x).cos.const_mul k).mul (angle_deriv (1-i) x).sin).mul
    ((angle_deriv 0 x).cos.add (angle_deriv 1 x).cos)).sub
    ((((angle_deriv 0 x).sin.const_mul k).mul (angle_deriv 1 x).sin).mul (angle_deriv i x).sin)
  rw [show fderiv ℝ (D i) x = _ from h.fderiv]
  fin_cases i <;> simp [s,c,axis] <;> ring

private theorem hs (i : Fin 2) : ContDiff ℝ ∞ (s i) :=
  contDiff_sin.comp (contDiff_const.mul
    (contDiff_const.add (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff))

private theorem hc (i : Fin 2) : ContDiff ℝ ∞ (c i) :=
  contDiff_cos.comp (contDiff_const.mul
    (contDiff_const.add (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff))

def mode : PositiveMode domain (5 * π^2 / 9) where
  p := p
  smooth := ((hs 0).mul (hs 1)).mul ((hc 0).add (hc 1))
  pos := pos
  boundary := boundary
  D := D
  regular i := (((contDiff_const.mul (hc i)).mul (hs (1-i))).mul ((hc 0).add (hc 1))).sub
    (((contDiff_const.mul (hs 0)).mul (hs 1)).mul (hs i))
  partial_eq := first_deriv
  equation x _ := by simp [second_deriv, k, p]; ring

theorem exact_first : Triangle.eigenvalue frame.triangle 1 = 5 * π^2 / 9 :=
  mode.first norm_proj


/-- Numerical enclosure of the continuous level via rational bounds on π. -/
theorem interval :
    Triangle.eigenvalue frame.triangle 1 ∈ Icc (548311355616/100000000000:ℝ)
      (548311355617/100000000000) := by
  rw [exact_first]
  constructor
  · linarith only [pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2]
  · linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2]

end ShapeAnalysis.FEM.Reference.Sine
