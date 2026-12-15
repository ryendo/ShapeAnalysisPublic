import TriangleSimplicity.Dilation
import TriangleSimplicity.Potential

/-! Direct evaluation of the mass and shifted gradient energy of a
polynomial times the normalized moving sine on a single open wing. -/
noncomputable section
open MeasureTheory Real Set
namespace TriangleSimplicity.Ritz
open Fibre

def height (d t : ℝ) := 1 - d*(2*t)

def waveTrial (P : ℝ → ℝ) (d t v : ℝ) := wave (P t) (height d t) v

/-- Here t = |ξ| / (2ℓ) and v is the vertical coordinate divided by
the maximum height. The two partial derivatives are in t and v. -/
def waveSection (P : ℝ → ℝ) (d l t : ℝ) :=
  (∫ v in (0:ℝ)..height d t, (_root_.deriv (fun u => waveTrial P d u v) t)^2) / (4*l) +
  l * (((∫ v in (0:ℝ)..height d t, (_root_.deriv (waveTrial P d t) v)^2) -
    π^2 * (∫ v in (0:ℝ)..height d t, waveTrial P d t v^2))/d -
      21.1 * (∫ v in (0:ℝ)..height d t, waveTrial P d t v^2))

theorem height_pos_wide {d t : ℝ} (hd : 0 < d) (hu : d ≤ 0.375) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < height d t := by unfold height; nlinarith [ht.2]

theorem height_pos {d t : ℝ} (hd : 0 < d) (hu : d ≤ 0.1401) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < height d t := height_pos_wide hd (by linarith) ht

theorem change_height (d t : ℝ) : HasDerivAt (height d) (-2*d) t := by
  convert! (((hasDerivAt_id' t).const_mul 2).const_mul d).const_sub 1 using 1
  ring

private theorem reduce {d l t : ℝ} (hd : 0 < d) (hl : 0 < l) (hh : 0 < height d t)
    (p a : ℝ) :
    (a^2+(3+4*π^2)/12*(p*(-2*d)/height d t)^2)/(4*l) +
      l*(((p/height d t)^2*π^2-π^2*p^2)/d - 21.1*p^2) =
    (1/(4*l))*a^2+l*(potential (π^2) d l (2*t)*p^2 - 21.1*p^2) := by
  rw [original hd hl (sub_pos.mp hh)]
  change _ = (1/(4*l))*a^2+l*((π^2/d*((height d t)⁻¹^2-1)+
    (3+4*π^2)/12*(d/(l*height d t))^2)*p^2 - 21.1*p^2)
  field_simp
  ring

theorem section_eq {P : ℝ → ℝ} {d l t : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hh : 0 < height d t) (hp : DifferentiableAt ℝ P t) :
    waveSection P d l t = (1/(4*l))*(_root_.deriv P t)^2 +
      l*(potential (π^2) d l (2*t)*(P t)^2 - 21.1*(P t)^2) := by
  have hx (v : ℝ) : _root_.deriv (fun r => waveTrial P d r v) t =
      horizontal (P t) (_root_.deriv P t) (height d t) (-2*d) v :=
    (wave_x hp.hasDerivAt (change_height d t) hh v).deriv
  have hv (v : ℝ) : _root_.deriv (waveTrial P d t) v =
      transverse (P t) (height d t) v := (wave_v _ _ _).deriv
  unfold waveSection
  simp_rw [hx,hv]
  rw [Fibre.gram hh,norm_wave_v hh,show waveTrial P d t = wave (P t) (height d t) from rfl,
    mass_wave hh]
  exact reduce hd hl hh _ _

theorem trial_diff (a : Pair) (u v t : ℝ) : DifferentiableAt ℝ (trial a u v) t :=
  (((derivative (taper a.f) t).const_mul u).add
    ((derivative (taper a.g) t).const_mul v)).differentiableAt

theorem wave_energy (a : Pair) (u v : ℝ) {d l : ℝ} (hd : 0 < d)
    (hu : d ≤ 0.1401) (hl : 0 < l) :
    (∫ t in (0:ℝ)..1, waveSection (trial a u v) d l t) = wing a d l u v := by
  let P := trial a u v
  have hP : Continuous P := (show Differentiable ℝ P from trial_diff a u v).continuous
  have hP' : Continuous (_root_.deriv P) := by
    unfold P; rw [trial_derivative]; unfold blend; fun_prop
  have hf : ContinuousOn (fun t => potential (π^2) d l (2*t)*P t^2) (Icc 0 1) := by
    unfold potential
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (hP.pow 2).continuousOn
    exact fun t ht => (sq_pos_of_pos (height_pos hd hu ht)).ne'
  have hi := (hP'.pow 2).intervalIntegrable (μ := volume) 0 1
  have hj := (hP.pow 2).intervalIntegrable (μ := volume) 0 1
  have hk : IntervalIntegrable (fun t => potential (π^2) d l (2*t)*P t^2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  refine (intervalIntegral.integral_congr (g := fun t => (1/(4*l))*(_root_.deriv P t)^2+
    l*(potential (π^2) d l (2*t)*P t^2 - 21.1*P t^2)) ?_).trans ?_
  · rw [uIcc_of_le zero_le_one]
    exact fun t ht => section_eq hd hl (height_pos hd hu ht) (trial_diff a u v t)
  erw [intervalIntegral.integral_add (hi.const_mul (1/(4*l))) ((hk.sub (hj.const_mul 21.1)).const_mul l),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hk (hj.const_mul 21.1),intervalIntegral.integral_const_mul]
  simp only [P,wing,power,Pi.pow_apply,pow_zero,one_mul]
  ring

end TriangleSimplicity.Ritz
