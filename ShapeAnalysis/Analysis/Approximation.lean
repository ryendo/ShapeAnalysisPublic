import ShapeAnalysis.Analysis.Ramp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Smooth approximation of a finite minimum of affine functions. -/
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace ShapeAnalysis.FEM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The uncut approximation agrees in value and in the chosen slope at each
fixed point for all sufficiently large n. At ties the first branch is selected. -/
structure Approx (f : E → ℝ) (D : E → E →L[ℝ] ℝ) where
  F : ℕ → E → ℝ
  smooth (n) : ContDiff ℝ ∞ (F n)
  C : ℝ
  pos : 0 ≤ C
  lower (n x) : f x ≤ F n x
  upper (n x) : F n x ≤ f x + C / rate n
  bounded (n x) : ‖fderiv ℝ (F n) x‖ ≤ C
  exactAt (x) : ∀ᶠ n in atTop, F n x = f x ∧ HasFDerivAt (F n) (D x) x

def affine (b : ℝ) (p : E →L[ℝ] ℝ) : Approx (fun x => b + p x) (fun _ => p) where
  F _ x := b + p x
  smooth _ := contDiff_const.add p.contDiff
  C := ‖p‖
  pos := norm_nonneg _
  lower _ _ := le_rfl
  upper n _ := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (rate_pos n).le)
  bounded _ x := by rw [(p.hasFDerivAt.const_add b (x := x)).fderiv]
  exactAt _ := Eventually.of_forall fun _ => ⟨rfl, p.hasFDerivAt.const_add b⟩

def chooseSlope (f g : E → ℝ) (D G : E → E →L[ℝ] ℝ) (x : E) :=
  if f x ≤ g x then D x else G x

private theorem ramp_chain_bound {B L : ℝ} (hb : 0 ≤ B)
    (h : ∀ t, ‖deriv profile t‖ ≤ B) (n : ℕ) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hl : ‖fderiv ℝ f x‖ ≤ L) :
    ‖fderiv ℝ (ramp n ∘ f) x‖ ≤ B*L := by
  rw [((ramp_deriv n _).comp_hasFDerivAt x hf.hasFDerivAt).fderiv, norm_smul]
  exact mul_le_mul (h _) hl (norm_nonneg _) hb

private theorem exact_min {x : E} {f g : E → ℝ} {D G : E → E →L[ℝ] ℝ}
    (a : Approx f D) (b : Approx g G) :
    ∀ᶠ n in atTop, a.F n x - ramp n (a.F n x - b.F n x) = min (f x) (g x) ∧
      HasFDerivAt (fun y => a.F n y - ramp n (a.F n y - b.F n y)) (chooseSlope f g D G x) x := by
  rcases le_or_gt (f x) (g x) with h | h
  · filter_upwards [a.exactAt x, b.exactAt x] with n hn hm
    have he : ∀ᶠ y in 𝓝 x, rate n * (a.F n y - b.F n y) < 1 :=
      (continuous_const.mul ((a.smooth n).continuous.sub (b.smooth n).continuous)).continuousAt
        (gt_mem_nhds (by simp only [Pi.mul_apply, Pi.sub_apply, hn.1, hm.1]; nlinarith [rate_pos n]))
    rw [chooseSlope, if_pos h, min_eq_left h, ramp_zero he.self_of_nhds.le, sub_zero]
    refine ⟨hn.1, hn.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [he] with y hy
    rw [ramp_zero hy.le, sub_zero]
  · have ht := tendsto_rate.atTop_mul_const (sub_pos.mpr h)
    filter_upwards [a.exactAt x, b.exactAt x, ht.eventually (eventually_gt_atTop 2)] with n hn hm ht'
    have he : ∀ᶠ y in 𝓝 x, 2 < rate n * (a.F n y - b.F n y) :=
      (continuous_const.mul ((a.smooth n).continuous.sub (b.smooth n).continuous)).continuousAt
        (lt_mem_nhds (by simp only [Pi.mul_apply, Pi.sub_apply, hn.1, hm.1]; exact ht'))
    rw [chooseSlope, if_neg h.not_ge, min_eq_right h.le, ramp_id he.self_of_nhds.le, sub_sub_cancel]
    refine ⟨hm.1, hm.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [he] with y hy
    rw [ramp_id hy.le, sub_sub_cancel]

def Approx.minimum {f g : E → ℝ} {D G : E → E →L[ℝ] ℝ}
    (a : Approx f D) (b : Approx g G) :
    Approx (fun x => min (f x) (g x)) (chooseSlope f g D G) := by
  let B := profile_bound.choose
  have hb : 0 ≤ B := zero_le_one.trans profile_bound.choose_spec.1
  have hc := a.pos
  have hd := b.pos
  refine ⟨fun n x => a.F n x - ramp n (a.F n x - b.F n x),
    fun n => (a.smooth n).sub ((ramp_smooth n).comp ((a.smooth n).sub (b.smooth n))),
    a.C + b.C + 2 + B*(a.C + b.C), by positivity, ?_, ?_, ?_, fun _ => exact_min a b⟩
  · intro n x
    have h := (ramp_bounds n (a.F n x - b.F n x)).2.1
    rcases le_total (a.F n x) (b.F n x) with hl | hl
    · rw [max_eq_right (by linarith)] at h
      linarith [min_le_left (f x) (g x), a.lower n x]
    · rw [max_eq_left (by linarith)] at h
      linarith [min_le_right (f x) (g x), b.lower n x]
  · intro n x
    obtain ⟨h₀, _, h₁⟩ := ramp_bounds n (a.F n x - b.F n x)
    have hp := rate_pos n
    rw [add_div, add_div, add_div]
    rcases le_total (f x) (g x) with hl | hl
    · rw [min_eq_left hl]
      linarith [a.upper n x, show 0 ≤ b.C/rate n by positivity,
        show 0 ≤ 2/rate n by positivity, show 0 ≤ B*(a.C+b.C)/rate n by positivity]
    · rw [min_eq_right hl]
      linarith [b.upper n x, le_max_left (a.F n x - b.F n x) 0,
        show 0 ≤ a.C/rate n by positivity, show 0 ≤ B*(a.C+b.C)/rate n by positivity]
  · intro n x
    have da := (a.smooth n).differentiable (by simp) x
    have db := (b.smooth n).differentiable (by simp) x
    have dr := ((ramp_smooth n).differentiable (by simp) _).comp x (da.sub db)
    change ‖fderiv ℝ (a.F n - ramp n ∘ (a.F n - b.F n)) x‖ ≤ _
    rw [(da.hasFDerivAt.sub dr.hasFDerivAt).fderiv]
    refine (norm_sub_le _ _).trans (add_le_add (by linarith [a.bounded n x]) ?_)
    apply ramp_chain_bound hb profile_bound.choose_spec.2 _ (da.sub db)
    rw [(da.hasFDerivAt.sub db.hasFDerivAt).fderiv]
    exact (norm_sub_le _ _).trans (add_le_add (a.bounded n x) (b.bounded n x))

namespace Approx
variable {f : E → ℝ} {D : E → E →L[ℝ] ℝ} (a : Approx f D)

def cut (n : ℕ) (x : E) := ramp n (a.F n x - (a.C+1) / rate n)

theorem cut_smooth (n) : ContDiff ℝ ∞ (a.cut n) :=
  (ramp_smooth n).comp ((a.smooth n).sub contDiff_const)

theorem cut_support (hf : Continuous f) (n : ℕ) :
    tsupport (a.cut n) ⊆ {x | 0 < f x} := by
  have hp := rate_pos n
  have h : Function.support (a.cut n) ⊆ {x | 1/rate n ≤ f x} := by
    intro x hx
    by_contra! hn
    change ¬1 / rate n ≤ f x at hn
    apply hx
    apply ramp_zero
    have he : a.F n x - (a.C+1)/rate n ≤ 0 := by
      rw [add_div]
      linarith [a.upper n x]
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le he).trans zero_le_one
  exact (closure_minimal h (isClosed_le continuous_const hf)).trans
    (fun _ hx => (one_div_pos.mpr hp).trans_le hx)

theorem cut_bound (n : ℕ) (x : E) (h : 0 < f x) :
    0 ≤ a.cut n x ∧ a.cut n x ≤ f x := by
  obtain ⟨h0, h1, _⟩ := ramp_bounds n (a.F n x - (a.C+1)/rate n)
  refine ⟨h0, h1.trans (max_le ?_ h.le)⟩
  rw [add_div]
  linarith [a.upper n x, one_div_pos.mpr (rate_pos n)]

theorem cut_grad_bound (n : ℕ) (x : E) :
    ‖fderiv ℝ (a.cut n) x‖ ≤ profile_bound.choose * a.C := by
  have d := (a.smooth n).differentiable (by simp) x
  change ‖fderiv ℝ (ramp n ∘ fun y => a.F n y - (a.C+1) / rate n) x‖ ≤ _
  refine ramp_chain_bound (zero_le_one.trans profile_bound.choose_spec.1)
    profile_bound.choose_spec.2 n (d.sub_const _) ?_
  rw [(d.hasFDerivAt.sub_const _).fderiv]
  exact a.bounded n x

theorem cut_limit (x : E) (h : 0 < f x) :
    Tendsto (fun n => a.cut n x) atTop (𝓝 (f x)) ∧
      ∀ᶠ n in atTop, fderiv ℝ (a.cut n) x = D x := by
  have ht := tendsto_rate.atTop_mul_const h
  have he : ∀ᶠ n in atTop, a.cut n x = f x - (a.C+1)/rate n ∧
      fderiv ℝ (a.cut n) x = D x := by
    filter_upwards [a.exactAt x, ht.eventually (eventually_gt_atTop (a.C+1+2))] with n hn hn'
    have hd : ∀ᶠ y in 𝓝 x, 2 < rate n * (a.F n y - (a.C+1)/rate n) :=
      (continuous_const.mul ((a.smooth n).continuous.sub continuous_const)).continuousAt
        (lt_mem_nhds (by
          change 2 < rate n * (a.F n x - _)
          rw [hn.1, mul_sub, mul_div_cancel₀ _ (rate_pos n).ne']
          linarith))
    refine ⟨(ramp_id hd.self_of_nhds.le).trans (by rw [hn.1]), ?_⟩
    exact ((hn.2.sub_const ((a.C+1)/rate n)).congr_of_eventuallyEq
      (hd.mono fun y hy => ramp_id hy.le)).fderiv
  refine ⟨?_, he.mono fun _ hn => hn.2⟩
  have hc : Tendsto (fun n => f x - (a.C+1)/rate n) atTop (𝓝 (f x)) := by
    simpa using (tendsto_const_nhds (x := f x)).sub (tendsto_const_nhds.div_atTop tendsto_rate
      (a := a.C+1))
  exact hc.congr' (he.mono fun _ hn => hn.1.symm)

end Approx
end ShapeAnalysis.FEM
