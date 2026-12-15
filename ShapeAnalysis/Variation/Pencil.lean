import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import ShapeAnalysis.Variation.Branch

/-! A quadratic symmetric pencil with fixed mass. No eigenbranch is supplied. -/
noncomputable section
open Filter Topology Set
namespace ShapeAnalysis.Pencil
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q B C M : Form E} {μ : ℝ → ℝ} {u : E} {c : ℝ}

section Calculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def energy (Q B C : F) (t : ℝ) := Q + t • B + t^2 • C
def velocity (B C : F) (t : ℝ) := B + (2*t) • C

theorem energy_derivative (Q B C : F) (s : ℝ) :
    HasDerivAt (energy Q B C) (velocity B C s) s := by
  simpa [energy,velocity] using! (((hasDerivAt_const s Q).add
    ((hasDerivAt_id' s).smul_const B)).add (((hasDerivAt_id' s).pow 2).smul_const C))

theorem velocity_derivative (B C : F) :
    HasDerivAt (velocity B C) ((2:ℝ) • C) 0 := by
  simpa only [mul_one] using! (((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const C).const_add B

theorem reg_cont (Q B C M R : F) {t : ℝ} (h : ContinuousAt μ t) :
    ContinuousAt (fun s => energy Q B C s - μ s • M + R) t :=
  ((energy_derivative Q B C t).continuousAt.sub (h.smul continuousAt_const)).add continuousAt_const

theorem reg_deriv (Q B C M R : F) {r : ℝ} (h : HasDerivAt μ r 0) :
    HasDerivAt (fun s => energy Q B C s - μ s • M + R) (B-r • M) 0 := by
  simpa [velocity] using! (((energy_derivative Q B C 0).sub (h.smul_const M)).add_const R)

theorem scale_deriv (Q B C : F) (s r : ℝ) :
    HasDerivAt (fun t => r • energy Q B C t) (r • velocity B C s) s :=
  (energy_derivative Q B C s).const_smul r

omit [NormedSpace ℝ F] in
theorem near_zero {H : ℝ → F} (h : ContinuousAt H 0) (hc : 0 < c) :
    ∀ᶠ t in 𝓝 0, ‖H t - H 0‖ < c/2 :=
  (h.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using half_pos hc))

end Calculus

def regularized (Q B C M : Form E) (μ : ℝ → ℝ) (u : E) (t : ℝ) :=
  energy Q B C t - μ t • M + (2*μ 0) • (M u).smulRight (M u)

def load (M : Form E) (μ : ℝ → ℝ) (u : E) := (2*μ 0) • M u

theorem normalized_solution {t : ℝ}
    (h : ∃ x : E, x ≠ 0 ∧ ∀ y, energy Q B C t x y = μ t * M x y)
    (hc : 0 < c) (hl : ∀ x, c*‖x‖ ≤ ‖regularized Q B C M μ u t x‖) :
    ∃ z, M u z = 1 ∧ (∀ y, energy Q B C t z y = μ t * M z y) ∧
      regularized Q B C M μ u t z = load M μ u := by
  obtain ⟨x,hx,he⟩ := h
  have hn : M u x ≠ 0 := by
    intro e
    have hz : regularized Q B C M μ u t x = 0 := by
      ext y
      change energy Q B C t x y - μ t * M x y + 2*μ 0*(M u x * M u y) = 0
      rw [he,e]; ring
    have hb := hl x
    rw [hz,norm_zero] at hb
    exact (mul_pos hc (norm_pos_iff.mpr hx)).not_ge hb
  let z := (M u x)⁻¹ • x
  have hm : M u z = 1 := by unfold z; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  have hz (y) : energy Q B C t z y = μ t * M z y := by
    unfold z
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,he,mul_left_comm]
  refine ⟨z,hm,hz,?_⟩
  ext y
  change energy Q B C t z y - μ t * M z y + 2*μ 0*(M u z * M u y) = 2*μ 0*M u y
  rw [hm,hz]; ring

private theorem first {z : ℝ → E} {s : ℝ} (hz : ContinuousAt z s)
    (hm : M (z s) (z s) ≠ 0)
    (hl : ∀ v, energy Q B C s v (z s) = μ s * M v (z s))
    (he : ∀ᶠ t in 𝓝 s, ∀ y, energy Q B C t (z t) y = μ t * M (z t) y) :
    HasDerivAt μ (velocity B C s (z s) (z s) / M (z s) (z s)) s := by
  let r := (M (z s) (z s))⁻¹
  have h := eigenbranch_hasDerivAt (scale_deriv Q B C s r)
    (hasDerivAt_const s (r • M)) hz (by
      change r * M (z s) (z s) = 1
      exact inv_mul_cancel₀ hm)
    (μ := μ) (fun v => by
      change r * energy Q B C s v (z s) = μ s * (r * M v (z s))
      rw [hl,mul_left_comm])
    (he.mono fun t ht y => by
      change r * energy Q B C t (z t) y = μ t * (r * M (z t) y)
      rw [ht,mul_left_comm])
  simpa [div_eq_inv_mul,r] using h


/-- Overlap normalization fixes the sign and scale, including at negative times. -/
theorem branch (hc : 0 < c)
    (hl : ∀ x, c*‖x‖ ≤ ‖regularized Q B C M μ u 0 x‖)
    (hu : M u u = 1) (hq : ∀ v, Q u v = μ 0 * M u v)
    (he : ∀ᶠ t in 𝓝 0, ∃ x : E, x ≠ 0 ∧ ∀ y, energy Q B C t x y = μ t * M x y)
    (hμ : ∀ᶠ t in 𝓝 0, ContinuousAt μ t) :
    ∃ z : ℝ → E, z 0 = u ∧ ∀ᶠ t in 𝓝 0, ContinuousAt z t ∧ M u (z t) = 1 ∧
      (∀ y, energy Q B C t (z t) y = μ t * M (z t) y) ∧
      regularized Q B C M μ u t (z t) = load M μ u := by
  let H := regularized Q B C M μ u
  have hH : ∀ᶠ t in 𝓝 0, ContinuousAt H t := by
    filter_upwards [hμ] with t ht
    exact reg_cont Q B C M ((2*μ 0) • (M u).smulRight (M u)) ht
  have hb : ∀ᶠ t in 𝓝 0, ∀ x, c/2*‖x‖ ≤ ‖H t x‖ := by
    have h := near_zero (F := Form E) (H := H) hH.self_of_nhds hc
    exact h.mono fun _ ht => stable_near hl ht.le
  have hs := (he.and hb).mono fun _ ht => normalized_solution ht.1 (half_pos hc) ht.2
  classical
  let z (t : ℝ) := if h : ∃ x, M u x = 1 ∧
      (∀ y, energy Q B C t x y = μ t * M x y) ∧ H t x = load M μ u then h.choose else u
  have hz : ∀ᶠ t in 𝓝 0, M u (z t) = 1 ∧ (∀ y, energy Q B C t (z t) y = μ t * M (z t) y) ∧
      H t (z t) = load M μ u := by
    filter_upwards [hs] with t ht
    unfold z
    rw [dif_pos ht]
    exact ht.choose_spec
  have heq := hz.mono fun _ ht => ht.2.2
  refine ⟨z,?_,?_⟩
  · have h0 : H 0 u = load M μ u := by
      ext v
      change energy Q B C 0 u v - μ 0 * M u v + 2*μ 0*(M u u * M u v) = 2*μ 0*M u v
      simp [energy,hq,hu]
    have h := hl (z 0 - u)
    change c * _ ≤ ‖H 0 _‖ at h
    rw [map_sub,heq.self_of_nhds,h0,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hc))
  · filter_upwards [hH,eventually_eventually_nhds.mpr hb,eventually_eventually_nhds.mpr heq,hz]
      with t ht h₁ h₂ h₃ using ⟨solution_continuous (half_pos hc) ht h₁ h₂,h₃⟩

variable [CompleteSpace E]

/-- The derivative vector is constructed together with the second derivative.
The prescribed overlap makes its mass component along u vanish. -/
theorem second (hc : 0 < c)
    (hl : ∀ x, c*‖x‖ ≤ ‖regularized Q B C M μ u 0 x‖)
    (hu : M u u = 1) (hq : ∀ v, Q u v = μ 0 * M u v)
    (hs : ∀ t x y, energy Q B C t x y = energy Q B C t y x)
    (hm : ∀ x y, M x y = M y x) (hb : ∀ x y, B x y = B y x)
    (he : ∀ᶠ t in 𝓝 0, ∃ x : E, x ≠ 0 ∧ ∀ y, energy Q B C t x y = μ t * M x y)
    (hμ : ∀ᶠ t in 𝓝 0, ContinuousAt μ t) :
    ∃ (z : ℝ → E) (w : E), z 0 = u ∧ HasDerivAt z w 0 ∧
      (∀ᶠ t in 𝓝 0, M u (z t) = 1 ∧ ∀ y, energy Q B C t (z t) y = μ t * M (z t) y) ∧
      M u w = 0 ∧ regularized Q B C M μ u 0 w = -((B-B u u • M) u) ∧
      HasDerivAt μ (B u u) 0 ∧ HasDerivAt (deriv μ) (2*(C u u + B w u)) 0 := by
  obtain ⟨z,hz,h⟩ := branch hc hl hu hq he hμ
  have h₀ := h.self_of_nhds.1
  have hm₀ : M (z 0) (z 0) = 1 := by rw [hz,hu]
  have hp : ∀ᶠ t in 𝓝 0, M (z t) (z t) ≠ 0 :=
    ((continuousAt_const (y := M) |>.clm_apply h₀).clm_apply h₀).eventually_ne
      (hm₀.trans_ne one_ne_zero)
  have he' := h.mono fun _ ht => ht.2.2.1
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt μ
      (velocity B C t (z t) (z t) / M (z t) (z t)) t := by
    filter_upwards [h,hp,eventually_eventually_nhds.mpr he'] with t ht hn ht'
    exact first ht.1 hn (fun v => by rw [hs,ht.2.2.1,hm]) ht'
  have ha : HasDerivAt μ (B u u) 0 := by simpa [velocity,hz,hu] using hd.self_of_nhds
  have hr : HasDerivAt (regularized Q B C M μ u) (B - B u u • M) 0 :=
    reg_deriv Q B C M _ ha
  obtain ⟨w,hw,hw'⟩ := solution_derivative hc hl hr (h.mono fun _ ht => ht.2.2.2) h₀
  have ho : M u w = 0 := by
    have h' := (hasDerivAt_const (0:ℝ) (M u)).clm_apply hw
    exact (show HasDerivAt (fun t => M u (z t)) (M u w) 0 by simpa using h').unique
      ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq (h.mono fun _ ht => ht.2.1))
  refine ⟨z,w,hz,hw,h.mono fun _ ht => ⟨ht.2.1,ht.2.2.1⟩,ho,?_,ha,?_⟩
  · rwa [hz] at hw'
  · have hq' := formRate_spec (velocity_derivative B C) hw
    have hm' := formRate_spec (hasDerivAt_const (0:ℝ) M) hw
    have hh := hq'.div hm' hp.self_of_nhds
    have hid : HasDerivAt (deriv μ)
        ((formRate (velocity B C 0) ((2:ℝ) • C) (z 0) w * M (z 0) (z 0) -
        velocity B C 0 (z 0) (z 0) * formRate M 0 (z 0) w) / M (z 0) (z 0)^2) 0 :=
      hh.congr_of_eventuallyEq (hd.mono fun _ ht => ht.deriv)
    convert hid using 1
    simp [formRate,velocity,hz,hu,hm w u,ho,hb u w]
    ring

end ShapeAnalysis.Pencil
