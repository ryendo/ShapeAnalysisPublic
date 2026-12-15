import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Quantitative recovery on a specified closed ball. -/
open Set Metric
namespace ShapeAnalysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f : E → F} {r m : ℝ}

/-- A lower Lipschitz bound on the whole parameter ball and an observation
ball on which the inverse exists. Both balls include their boundary. -/
structure RecoveryOn (f : E → F) (r m : ℝ) : Prop where
  radius : 0 < r
  margin : 0 < m
  lower : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
    m * dist x y ≤ dist (f x) (f y)
  covers : SurjOn f (closedBall 0 r) (closedBall (f 0) (m*r))

namespace RecoveryOn
variable (h : RecoveryOn f r m)
include h

theorem stable {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist x y ≤ m⁻¹ * dist (f x) (f y) := by
  rw [← div_eq_inv_mul,le_div_iff₀ h.margin,mul_comm]
  exact h.lower x (by simpa using hx) y (by simpa using hy)

theorem solve {w : F} (hw : dist w (f 0) ≤ m*r) : ∃! z, ‖z‖ ≤ r ∧ f z = w := by
  obtain ⟨z,hz,rfl⟩ := h.covers (mem_closedBall.mpr hw)
  have hn : ‖z‖ ≤ r := by simpa using hz
  refine ⟨z,⟨hn,rfl⟩,?_⟩
  intro y hy
  simpa [hy.2] using h.stable hy.1 hn

theorem noisy {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) {w : F} {δ ε : ℝ}
    (hd : dist (f x) w ≤ δ) (he : dist (f y) w ≤ ε) :
    dist x y ≤ m⁻¹ * (δ+ε) :=
  (h.stable hx hy).trans (mul_le_mul_of_nonneg_left
    ((dist_triangle_right _ _ w).trans (add_le_add hd he)) (inv_pos.mpr h.margin).le)

theorem rescale {g : E → F} (B : F → F) (hinj : Function.Injective B) {c m' : ℝ}
    (hc : 0 < c) (hm : 0 < m') (hm' : m' ≤ c*m)
    (hb : ∀ x y, c * dist (B x) (B y) ≤ dist x y)
    (he : ∀ x, B (g x) = f x) : RecoveryOn g r m' := by
  refine ⟨h.radius,hm,?_,?_⟩
  · intro x hx y hy
    calc
      _ ≤ c*m * dist x y := mul_le_mul_of_nonneg_right hm' dist_nonneg
      _ ≤ c * dist (f x) (f y) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.lower x hx y hy) hc.le
      _ ≤ _ := by rw [← he,← he]; exact hb _ _
  · intro w hw
    have hk : B w ∈ closedBall (f 0) (m*r) := by
      rw [mem_closedBall,← he]
      apply le_of_mul_le_mul_left _ hc
      rw [← mul_assoc]
      exact (hb _ _).trans ((mem_closedBall.mp hw).trans
        (mul_le_mul_of_nonneg_right hm' h.radius.le))
    obtain ⟨z,hz,heq⟩ := h.covers hk
    exact ⟨z,hz,hinj ((he z).trans heq)⟩

end RecoveryOn

theorem recoveryOn_of_approx [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    {L : E →L[ℝ] F} {K ε : ℝ} (hr : 0 < r) (hm : 0 < m) (hk : 0 < K)
    (he : 0 ≤ ε) (hc : m + ε ≤ K⁻¹)
    (hl : ∀ v, ‖v‖ ≤ K * ‖L v‖)
    (ha : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y - L (x-y)‖ ≤ ε * ‖x-y‖) :
    RecoveryOn f r m := by
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change L v = 0 at hv
    simpa [hv] using hl v
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  choose g hg using hs
  let G : L.NonlinearRightInverse := ⟨g,⟨K,hk.le⟩,fun y => by
    change ‖g y‖ ≤ K*‖y‖
    simpa [hg] using hl (g y),hg⟩
  have ha' : ApproximatesLinearOn f L (closedBall 0 r) ⟨ε,he⟩ :=
    fun x hx y hy => ha x y (by simpa using hx) (by simpa using hy)
  refine ⟨hr,hm,?_,?_⟩
  · intro x hx y hy
    have hb := norm_le_norm_sub_add (L (x-y)) (f x - f y)
    rw [norm_sub_rev] at hb
    have h₁ : (m+ε)*‖x-y‖ ≤ ‖L (x-y)‖ := by
      apply (mul_le_mul_of_nonneg_right hc (norm_nonneg (x-y))).trans
      rw [← div_eq_inv_mul,div_le_iff₀ hk,mul_comm]
      exact hl _
    rw [dist_eq_norm,dist_eq_norm]
    linarith [ha x y (by simpa using hx) (by simpa using hy)]
  · have hsub := ha'.surjOn_closedBall_of_nonlinearRightInverse G hr.le (Subset.rfl)
    exact hsub.mono Subset.rfl (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (show m ≤ K⁻¹-ε by linarith) hr.le))

end ShapeAnalysis
