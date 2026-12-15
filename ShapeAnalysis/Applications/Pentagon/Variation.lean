import ShapeAnalysis.Applications.Pentagon
import ShapeAnalysis.Variation.Simple
import Intval2Lean.Audit

/-! Second variation of the first eigenvalue of the asymmetric pentagon. -/
noncomputable section
open Set SpectralGeometry SpectralGeometry.Sobolev
open ShapeAnalysis.SpecGeo ShapeAnalysis.SpecGeo.Motion
namespace ShapeAnalysis.Pentagon
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false


private theorem bounds : level Ω 1 ∈ Ioo 2.963671 2.963788 := laplacian_bounds.1

theorem first_isolated : IsolatedLevel Ω 1 0 6 := by
  have h : 6.621099 < level Ω 2 := laplacian_bounds.2.1
  exact IsolatedLevel.of_neighbors Ω 0 (fun e => by omega)
    ⟨level_pos _ _,bounds.2.trans (by norm_num)⟩ (lt_trans (by norm_num) h)

theorem relative : RelativeGap (level Ω 1) 0 6 (1/3) := by
  constructor <;> linarith [bounds.1,bounds.2]

/-- On the dilation Ω/(1+t) the curvature equals twice the true ground level. -/
theorem dilation_curvature :
    HasDerivAt (deriv (eigen Ω (ContinuousLinearMap.id ℝ _) 1)) (2*level Ω 1) 0 ∧
    deriv (deriv (eigen Ω (ContinuousLinearMap.id ℝ _) 1)) 0 ∈ Ioo 5.927342 5.927576 := by
  let I := ContinuousLinearMap.id ℝ (Euc 2)
  obtain ⟨u,w,hu,hw,_,hd⟩ := Motion.second I first_isolated
  have he : inner ℝ (gradZero Ω u) (gradZero Ω w) = 0 := by
    rw [hu.equation,show inner ℝ (valueZero Ω u) (valueZero Ω w) = 0 from hw.1,mul_zero]
  have hc : curvature I u w = 2*level Ω 1 := by
    unfold I
    rw [curvature,linearTerm_apply,quadratic_apply,Pullback.action_id,Pullback.action_id,
      real_inner_self_eq_norm_sq,hu.energy,real_inner_comm (gradZero Ω u) (gradZero Ω w),he]
    ring
  rw [hc] at hd
  refine ⟨hd,?_⟩
  rw [hd.deriv]
  constructor <;> linarith only [bounds.1,bounds.2]

/-- Uniform truncation error over all deformation directions in the operator unit ball. -/
theorem centered_error (A : Euc 2 →L[ℝ] Euc 2) (ha : ‖A‖ ≤ 1) {t : ℝ}
    (hp : 0 < t) (ht : t ≤ 1/126) :
    |(eigen Ω A 1 t - 2*level Ω 1 + eigen Ω A 1 (-t))/t^2 -
      deriv (deriv (eigen Ω A 1)) 0| ≤ 1335096*t := by
  have hl : level Ω 1 ≤ 3 := by linarith [bounds.2]
  have he : stability (level Ω 1) (1/3) = 1/3 := by
    rw [stability,min_eq_left (by linarith [bounds.1] : 1 ≤ level Ω 1),mul_one]
  have hq := level_pos Ω 1
  have hs : speed (level Ω 1) ‖A‖ ≤ 21 := by
    unfold speed
    linarith only [hl,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3 + 6*level Ω 1)]
  have hn : 0 ≤ speed (level Ω 1) ‖A‖ := by unfold speed; positivity
  have hc : cubicConstant (level Ω 1) ‖A‖ (1/3) ≤ 667548 := by
    unfold cubicConstant
    rw [he]
    dsimp only
    calc
      _ ≤ (2*21*(21/(1/3))^2+3*1^2*(21/(1/3)))*(1+3 : ℝ) := by gcongr
      _ = 667548 := by norm_num
  refine (centered first_isolated relative ?_ ?_ hp).trans ?_
  · rw [abs_of_pos hp]
    linarith only [ht,mul_le_mul_of_nonneg_left ha hp.le]
  · rw [abs_of_pos hp,he]
    linarith only [ht,mul_le_mul_of_nonneg_right hs hp.le]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hc]) hp.le

#intval2lean_check dilation_curvature
#intval2lean_check centered_error

end ShapeAnalysis.Pentagon
