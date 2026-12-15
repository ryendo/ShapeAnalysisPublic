import ShapeAnalysis.Schrodinger.WaterForceOptimization
import Intval2Lean.Audit

/-! A check on the scope of the geometry tests. Both endpoints of
the desired angle interval survive those tests on an entire rectangle
of OH lengths. No statement about electronic optimality follows. -/
noncomputable section
open Set Real
namespace ShapeAnalysis.Schrodinger.Water

private theorem survives {x : Space} (hx : x ∈ shapes)
    (ha : 90 ≤ bondAngle x) (h₀ : x 0 ∈ Icc 1 2) (h₁ : x 1 ∈ Icc 1 2) :
    1 ≤ hh x ∧ (system x).repulsion ≤ 17 ∧ forceRegion x := by
  rw [bondAngle_eq hx] at ha
  have hc : angleCos x ≤ 0 := by
    apply cos_nonpos_of_pi_div_two_le_of_le
    · linarith only [mul_le_mul_of_nonneg_right ha pi_pos.le]
    linarith only [mul_le_mul_of_nonneg_right hx.2.2.1.2 pi_pos.le,pi_pos]
  have h := hx.1
  have k := hx.2.1
  have hd : 1 ≤ hh x := by
    have he : 1^2 ≤ hh x ^ 2 := by
      rw [cosine_law]
      linarith only [pow_le_pow_left₀ zero_le_one h₀.1 2,sq_nonneg (x 1),
        mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*x 0*x 1) hc]
    exact le_of_sq_le_sq he (hh_pos hx).le
  have hn : (system x).repulsion ≤ 17 := by
    rw [nuclear_cost hx]
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) one_pos h₀.1,
      div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) one_pos h₁.1,
      one_div_le_one_div_of_le one_pos hd]
  have hb : 0 ≤ x 1 - x 0 * angleCos x :=
    sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos h.le hc).trans k.le)
  have hu : x 1 - x 0 * angleCos x ≤ 4 := by
    have ht : -1 ≤ angleCos x := neg_one_le_cos _
    linarith only [h₀.2,h₁.2,mul_le_mul_of_nonneg_left ht h.le]
  have hp : |push x + 8| ≤ 24 := by
    have ht : 1 ≤ hh x ^ 3 := one_le_pow₀ hd
    have hs := mul_le_mul (pow_le_pow_left₀ k.le h₁.2 2) hu hb (by norm_num)
    have hg : 0 ≤ push x := by unfold push; positivity
    have he : push x ≤ 16 := by
      rw [push,div_le_iff₀ (by positivity)]
      linarith only [ht,hs]
    rw [abs_of_nonneg (by positivity)]
    linarith only [he]
  refine ⟨hd,hn,fun _ => by linarith [h₁.1],?_⟩
  intro a ha
  have hq : 1/4 ≤ a^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) ha.1 2]
  have hj : 69 ≤ a^2*(44065/128) - a*(system x).repulsion := by
    linarith only [hq,ha.2,mul_le_mul_of_nonneg_left hn (by linarith [ha.1] : 0 ≤ a)]
  have hl := mul_le_mul (show 2*a-1 ≤ 1 by linarith [ha.2]) hp (abs_nonneg _) zero_le_one
  have hr := mul_le_mul (show 8 ≤ 8*(x 1)^2 by linarith [one_le_pow₀ (n := 2) h₁.1])
    hj (by norm_num) (by positivity)
  linarith only [hl,hr]

theorem candidate_rectangle (r s θ : ℝ) (hr : r ∈ Icc 1 2) (hs : s ∈ Icc 1 2)
    (ha : θ ∈ Icc 90 180) :
    ∃ x ∈ boundedShapes 2, x 0 = r ∧ x 1 = s ∧ bondAngle x = θ ∧ candidate x := by
  let x : Space := !₂[r,s,θ]
  have hx : x ∈ shapes := by
    change 0 < r ∧ 0 < s ∧ θ ∈ Icc 0 180 ∧ (θ = 0 → r ≠ s)
    exact ⟨zero_lt_one.trans_le hr.1,zero_lt_one.trans_le hs.1,
      ⟨by linarith [ha.1],ha.2⟩,fun h => by linarith [ha.1]⟩
  have he : bondAngle x = θ := bondAngle_eq hx
  have hb : 90 ≤ bondAngle x := he.symm ▸ ha.1
  obtain ⟨hd,hn,hf⟩ := survives hx hb hr hs
  rw [nuclear_cost hx] at hn
  have ht := survives (exchange_valid hx) (by rw [exchange_angle hx]; exact hb) hs hr
  exact ⟨x,⟨hx,hr.2,hs.2⟩,rfl,rfl,he,by linarith only [hd],by linarith only [hn],hf,ht.2.2⟩

#intval2lean_check candidate_rectangle

end ShapeAnalysis.Schrodinger.Water
