import ShapeAnalysis.Schrodinger.WaterMove
import Mathlib.Tactic.Module

/-! A shape variation along the hydrogen–hydrogen axis. The farther
hydrogen moves away from the nearer one. Its distance to oxygen cannot
decrease. A simultaneous dilation controls the electronic contribution. -/
noncomputable section
open Set Real
namespace ShapeAnalysis.Schrodinger.Water

def hh (x : Space) := ‖(system x).pos 1 - (system x).pos 2‖

variable {x : Space}

theorem hh_pos (hx : x ∈ shapes) : 0 < hh x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr ((distinct hx).ne (by decide : (1:Fin 3) ≠ 2)))

theorem hh_sq (x : Space) :
    hh x ^ 2 = (x 0 - x 1)^2 + 4*x 0*x 1 * sin (x 2*π/360)^2 := by
  let t := x 2*π/180
  have h : cos t = 1 - 2 * sin (x 2*π/360)^2 := by
    rw [show t = 2*(x 2*π/360) by unfold t; ring,cos_two_mul']
    linarith [sin_sq_add_cos_sq (x 2*π/360)]
  change ‖(!₂[x 0,0,0] : Space) - !₂[x 1*cos t,x 1*sin t,0]‖^2 = _
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,Fin.sum_univ_succ]
  linarith only [congrArg (fun z => x 1^2*z) (sin_sq_add_cos_sq t),
    congrArg (fun z => x 0*x 1*z) h]

private theorem hh_exchange (x : Space) : hh (exchange x) = hh x := by
  have he : hh (exchange x)^2 = hh x^2 := by
    rw [hh_sq,hh_sq]
    change (x 1-x 0)^2 + 4*x 1*x 0*sin (x 2*π/360)^2 = _
    ring
  have h (y) : 0 ≤ hh y := norm_nonneg _
  nlinarith [h x,h (exchange x)]

private theorem lengths (hx : x ∈ shapes) :
    ‖(system x).pos 1‖ = x 0 ∧ ‖(system x).pos 2‖ = x 1 := by
  have h0 : ‖(system x).pos 1‖^2 = (x 0)^2 := by
    simp [system,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  have h1 : ‖(system x).pos 2‖^2 = (x 1)^2 := by
    simp [system,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs]
    linarith only [congrArg (fun z => x 1^2*z) (sin_sq_add_cos_sq (x 2*π/180))]
  constructor
  · nlinarith [hx.1,norm_nonneg ((system x).pos 1)]
  · nlinarith [hx.2.1,norm_nonneg ((system x).pos 2)]

theorem nuclear_cost (hx : x ∈ shapes) :
    (system x).repulsion = 8/x 0 + 8/x 1 + 1/hh x := by
  rw [repulsion_formula,show (system x).pos 0 = 0 from rfl,zero_sub,zero_sub,
    norm_neg,norm_neg,(lengths hx).1,(lengths hx).2]
  rfl

/-- Represent an arbitrary new in-plane position by physical internal coordinates. -/
private theorem place (a : ℝ) (p : Space) (ha : 0 < a) (hp : 0 < ‖p‖)
    (hz : p 2 = 0) (hu : 0 ≤ p 1) (hne : p ≠ !₂[a,0,0]) :
    ∃ y ∈ shapes, y 0 = a ∧ y 1 = ‖p‖ ∧ (system y).pos 2 = p := by
  let t := arccos (p 0/‖p‖)
  let θ := t * 180 / π
  have hθ : θ * π/180 = t := by unfold θ; field_simp
  have hb : |p 0| ≤ ‖p‖ := PiLp.norm_apply_le p 0
  have hc : ‖p‖ * cos t = p 0 := by
    rw [show cos t = p 0/‖p‖ from cos_arccos
      ((le_div_iff₀ hp).mpr (by linarith [(abs_le.mp hb).1]))
      ((div_le_iff₀ hp).mpr (by linarith [(abs_le.mp hb).2]))]
    field_simp
  have ht := arccos_nonneg (p 0/‖p‖)
  have ht' := arccos_le_pi (p 0/‖p‖)
  have hs : ‖p‖ * sin t = p 1 := by
    have hn : ‖p‖^2 = (p 0)^2 + (p 1)^2 := by
      simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,Fin.sum_univ_succ,hz]
    have he : (‖p‖ * sin t)^2 = (p 1)^2 := by
      linarith only [hn,congrArg (fun z => z^2) hc,
        congrArg (fun z => ‖p‖^2*z) (sin_sq_add_cos_sq t)]
    nlinarith [mul_nonneg hp.le (sin_nonneg_of_nonneg_of_le_pi ht ht')]
  have pe : (!₂[‖p‖*cos (θ*π/180),‖p‖*sin (θ*π/180),0] : Space) = p := by
    rw [hθ,hc,hs]
    ext i
    fin_cases i <;> simp [hz]
  refine ⟨!₂[a,‖p‖,θ],⟨ha,hp,?_,?_⟩,rfl,rfl,pe⟩
  · change θ ∈ Icc (0:ℝ) 180
    unfold θ t
    exact ⟨by positivity,(div_le_iff₀ pi_pos).mpr (by linarith)⟩
  · change θ = 0 → a ≠ ‖p‖
    intro he ha'
    apply hne
    simpa [he,ha'] using pe.symm


private theorem stretch (hx : x ∈ shapes) (ho : x 0 ≤ x 1) {t : ℝ} (ht : 0 < t) :
    ∃ y ∈ shapes, displacement (system x) (system y) = t ∧
      (system y).repulsion ≤ (system x).repulsion + 1/(hh x + t) - 1/hh x := by
  let a := (system x).pos 1
  let b := (system x).pos 2
  let k := t/hh x
  let p := b + k • (b-a)
  have hd := hh_pos hx
  have hk : 0 < k := div_pos ht hd
  have ha : ‖a‖ = x 0 := (lengths hx).1
  have hb : ‖b‖ = x 1 := (lengths hx).2
  have hd' : ‖b-a‖ = hh x := norm_sub_rev _ _
  have hp : x 1 ≤ ‖p‖ := by
    rw [show p = (1+k) • b - k • a by unfold p; module]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_smul,norm_smul,ha,hb,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk,
      abs_of_pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ho hk.le]
  have he : ‖p-a‖ = hh x + t := by
    rw [show p-a = (1+k) • (b-a) by unfold p; module,norm_smul,hd',Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    unfold k
    field_simp
  have hn : p ≠ a := sub_ne_zero.mp (norm_pos_iff.mp (he.symm ▸ add_pos hd ht))
  have hz : p 2 = 0 := by simp [p,b,a,system]
  have hu : 0 ≤ p 1 := by
    have hπ := pi_pos
    have hh := hx.2.2.1
    have ht0 : 0 ≤ x 2 * π/180 := div_nonneg (mul_nonneg hh.1 hπ.le) (by norm_num)
    have htπ : x 2 * π/180 ≤ π := by
      linarith only [mul_le_mul_of_nonneg_right hh.2 hπ.le]
    have hs := sin_nonneg_of_nonneg_of_le_pi ht0 htπ
    have hr := hx.2.1
    simp [p,b,a,system]
    positivity
  obtain ⟨y,hy,hy0,hy1,hyp⟩ := place (x 0) p hx.1 (hx.2.1.trans_le hp) hz hu hn
  have hya : (system y).pos 1 = a := by
    change (!₂[y 0,0,0] : Space) = !₂[x 0,0,0]
    rw [hy0]
  have hh : hh y = hh x + t := by rw [hh,hya,hyp,norm_sub_rev,he]
  refine ⟨y,hy,?_,?_⟩
  · have he' : ‖b-p‖ = t := by
      rw [norm_sub_rev,show p-b = k • (b-a) by unfold p; abel,norm_smul,hd',
        Real.norm_eq_abs,abs_of_pos hk]
      exact div_mul_cancel₀ _ hd.ne'
    rw [displacement,Fin.sum_univ_three,hyp,hya,show (system x).pos 0 = (system y).pos 0 from rfl,
      show (system x).pos 1 = a from rfl,show (system x).pos 2 = b from rfl,
      show (system x).charge 2 = 1 from rfl,he']
    simp
  · rw [nuclear_cost hy,nuclear_cost hx,hy0,hy1,hh]
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) hx.2.1 hp]

/-- An actual competing configuration, valid also at collinear shapes. -/
theorem hh_competitor (hx : x ∈ shapes) {t : ℝ} (ht : 0 < t) (ht' : 8*t < 1) :
    ∃ z ∈ shapes, value z ≤ (1-8*t) * (value x + 1/(hh x+t) - 1/hh x) := by
  obtain ⟨w,hw,ho,hv,hhw⟩ : ∃ w ∈ shapes, w 0 ≤ w 1 ∧ value w = value x ∧ hh w = hh x := by
    rcases le_total (x 0) (x 1) with h|h
    · exact ⟨x,hx,h,rfl,rfl⟩
    exact ⟨exchange x,exchange_valid hx,h,exchange_value hx,hh_exchange x⟩
  obtain ⟨y,hy,hd,he⟩ := stretch hw ho ht
  have hp := sub_pos.mpr ht'
  refine ⟨_,scale_valid (inv_pos.mpr hp) hy,(move_scale hw hy hd.le hp).trans ?_⟩
  rw [hv,← hhw]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith only [he]

end ShapeAnalysis.Schrodinger.Water
