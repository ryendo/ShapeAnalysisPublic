import TriangleSimplicity.IntervalGap

/-! Differentiating a normalized sine on a moving section. -/
noncomputable section
open Real MeasureTheory Set
namespace TriangleSimplicity.Fibre

def dilate (v : ℝ) := mode v / 2 + v * deriv mode v

theorem deriv2 (v : ℝ) : HasDerivAt (deriv mode) (-π^2 * mode v) v := by
  rw [show deriv mode = fun t => π*cos (π*t) from funext fun t => (mode_deriv t).deriv]
  convert! (((hasDerivAt_id' v).const_mul π).cos.const_mul π) using 1
  unfold mode; ring

theorem dcont : Continuous (deriv mode) := mode_cont.continuous_deriv (by simp)

theorem dilate_cont : Continuous dilate :=
  (mode_cont.continuous.div_const _).add (continuous_id.mul dcont)

theorem dnorm : (∫ v in (0:ℝ)..1, deriv mode v ^ 2) = π^2/2 := by
  have he := mode_energy mode_cont (by simp [mode]) (by simp [mode])
  simp only [coeff,← sq,mode_norm] at he
  rw [he]; ring

theorem ortho : (∫ v in (0:ℝ)..1, mode v * dilate v) = 0 := by
  let G (v : ℝ) := v*mode v^2/2
  have h (v : ℝ) : HasDerivAt G (mode v * dilate v) v := by
    have e := (mode_cont.differentiable (by simp) v).hasDerivAt
    convert! ((hasDerivAt_id' v |>.mul (e.pow 2)).div_const 2) using 1
    unfold dilate; simp only [Pi.pow_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    ((mode_cont.continuous.mul dilate_cont).intervalIntegrable _ _)]
  simp [G,mode]

private theorem moment (v : ℝ) :
    HasDerivAt (fun x => x^2/2 * (mode x * deriv mode x) + π^2*x^3/6)
      (dilate v^2 - (1/4)*mode v^2) v := by
  have e := (mode_cont.differentiable (by simp) v).hasDerivAt
  have q : deriv mode v^2 + π^2 * mode v^2 = π^2 := by
    rw [(mode_deriv v).deriv,mode]
    linear_combination π^2 * sin_sq_add_cos_sq (π*v)
  have dx := hasDerivAt_id' v
  convert! (((dx.pow 2).div_const 2).mul (e.mul (deriv2 v))).add
    (((dx.pow 3).const_mul (π^2)).div_const 6) using 1
  unfold dilate
  simp only [Pi.pow_apply,Pi.mul_apply]
  linear_combination (v^2/2)*q

theorem dilation_norm : (∫ v in (0:ℝ)..1, dilate v^2) = (3+4*π^2)/24 := by
  have ha := (dilate_cont.pow 2).intervalIntegrable (μ := volume) 0 1
  have hb := ((mode_cont.continuous.pow 2).intervalIntegrable (μ := volume) 0 1).const_mul (1/4)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => moment v) (ha.sub hb)
  erw [intervalIntegral.integral_sub ha hb,intervalIntegral.integral_const_mul,mode_norm] at h
  simp [show mode 1 = 0 by simp [mode],Pi.pow_apply] at h
  linarith only [h]

/-- The coupling with the second transverse mode is nonzero. -/
theorem coupling : (∫ v in (0:ℝ)..1, dilate v * sin (2*π*v)) = 2/3 := by
  let G (v : ℝ) := -2*v*(cos (π*v))^3/3 + (6*mode v+mode v^3)/(9*π)
  have h (v : ℝ) : HasDerivAt G (dilate v * sin (2*π*v)) v := by
    have e := (mode_cont.differentiable (by simp) v).hasDerivAt
    have c := ((hasDerivAt_id' v).const_mul π).cos
    convert! ((((hasDerivAt_id' v).const_mul (-2)).mul (c.pow 3)).div_const 3).add
      (((e.const_mul 6).add (e.pow 3)).div_const (9*π)) using 1
    rw [dilate,(mode_deriv v).deriv,mode,show 2*π*v = 2*(π*v) by ring,sin_two_mul]
    field_simp
    simp only [Pi.pow_apply]
    linear_combination 18*cos (π*v)*sin_sq_add_cos_sq (π*v)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    ((dilate_cont.mul (show Continuous (fun t : ℝ => sin (2*π*t)) by fun_prop)).intervalIntegrable _ _)]
  simp [G,mode]
  ring

/-- Embed the shape on the unit interval into a section of width h.
The sine on the unit interval has squared norm 1/2. -/
def pack (h : ℝ) (f : ℝ → ℝ) (v : ℝ) := (√2/√h) * f (v/h)
def wave (p h : ℝ) := pack h (fun t => p*mode t)
def horizontal (p a h b : ℝ) :=
  pack h (fun t => a*mode t - (p*b/h)*dilate t)
def transverse (p h : ℝ) := pack h (fun t => (p/h)*deriv mode t)

theorem pair {h : ℝ} (hh : 0 < h) (f g : ℝ → ℝ) :
    (∫ v in (0:ℝ)..h, pack h f v * pack h g v) = 2 * ∫ t in (0:ℝ)..1, f t * g t := by
  have he (v : ℝ) : pack h f v * pack h g v = (2/h)*(f (v/h)*g (v/h)) := by
    rw [pack,pack,mul_mul_mul_comm,← sq,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hh.le]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div
    (fun t => f t*g t) hh.ne',zero_div,div_self hh.ne',smul_eq_mul]
  field_simp

theorem wave_x {P H : ℝ → ℝ} {p' h' x : ℝ} (hp : HasDerivAt P p' x)
    (hd : HasDerivAt H h' x) (hh : 0 < H x) (v : ℝ) :
    HasDerivAt (fun r => wave (P r) (H r) v) (horizontal (P x) p' (H x) h' v) x := by
  have hw := (hasDerivAt_const x (√2)).div (hd.sqrt hh.ne') (Real.sqrt_pos.mpr hh).ne'
  have hx := (mode_cont.differentiable (by simp) (v/H x)).hasDerivAt.comp x
    ((hasDerivAt_const x v).div hd hh.ne')
  convert! hw.mul (hp.mul hx) using 1
  simp only [horizontal,pack,dilate,Pi.mul_apply,Pi.div_apply,Function.comp_apply]
  have hs := Real.sqrt_pos.mpr hh
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

theorem wave_v (h p v : ℝ) :
    HasDerivAt (wave p h) (transverse p h v) v := by
  have hx := (mode_cont.differentiable (by simp) (v/h)).hasDerivAt.comp v
    ((hasDerivAt_id' v).div_const h)
  convert! (hx.const_mul p).const_mul (√2/√h) using 1
  simp only [transverse,pack]; ring

theorem mixed {h : ℝ} (hh : 0 < h) (p b : ℝ) :
    (∫ v in (0:ℝ)..h, horizontal p 0 h b v * pack h (fun t => sin (2*π*t)) v) =
      -(4/3)*(p*b/h) := by
  rw [horizontal,pair hh]
  simp only [zero_mul,zero_sub,neg_mul,mul_assoc,intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_const_mul]
  rw [show (∫ t in (0:ℝ)..1, dilate t * sin (2*(π*t))) = 2/3 by
    simpa only [mul_assoc] using coupling]
  ring

theorem gram {h : ℝ} (hh : 0 < h) (p a b : ℝ) :
    (∫ v in (0:ℝ)..h, horizontal p a h b v ^ 2) =
      a^2 + (3+4*π^2)/12 * (p*b/h)^2 := by
  simp only [horizontal,sq (pack _ _ _)]
  rw [pair hh]
  simp only [← sq]
  rw [square_sub (f := fun t => a*mode t) (continuous_const.mul mode_cont.continuous) dilate_cont]
  simp only [mul_pow,mul_assoc,intervalIntegral.integral_const_mul,ortho,mode_norm,dilation_norm]
  ring

theorem mass_wave {h : ℝ} (hh : 0 < h) (p : ℝ) :
    (∫ v in (0:ℝ)..h, wave p h v^2) = p^2 := by
  simp only [wave,sq (pack _ _ _)]
  rw [pair hh]
  simp only [← sq,mul_pow,intervalIntegral.integral_const_mul,mode_norm]
  ring

theorem norm_wave_v {h : ℝ} (hh : 0 < h) (p : ℝ) :
    (∫ v in (0:ℝ)..h, transverse p h v^2) = (p/h)^2*π^2 := by
  simp only [transverse,sq (pack _ _ _)]
  rw [pair hh]
  simp only [← sq,mul_pow,intervalIntegral.integral_const_mul,dnorm]
  ring

end TriangleSimplicity.Fibre
