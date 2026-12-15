import TriangleSimplicity.Riccati
import TriangleSimplicity.BarrierData

/-! A lower bound on a codimension-at-most-two subspace of the full
line. The two evaluation points are allowed to move with the shape. -/
noncomputable section
open Set MeasureTheory
namespace TriangleSimplicity.Barrier

def potential (s t : ℝ) := 17.7 * weight s t - 21.3
def density (s : ℝ) (f : ℝ → ℝ) (t : ℝ) := deriv f t ^ 2 + potential s t * f t ^ 2

structure Window (s : ℝ) (a b : ℤ) : Prop where
  nonneg : 0 ≤ s
  lt : s < 1
  left : (a:ℝ) ≤ 32*s
  right : 32*s ≤ (b:ℝ)

theorem Window.neg {s a b} (H : Window s a b) {t : ℝ} (ht : t ≤ 0) :
    affine (-5664) (32+b) t ≤ potential s t := by
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (le_max_left (-t/(1+s)) (t/(1-s))) (by norm_num : (0:ℝ) ≤ 17.7)) 21.3)
  unfold affine
  refine sub_le_sub_right ?_ _
  push_cast
  have hp : 0 < 1+s := by linarith [H.nonneg]
  have hp' : 0 < 32 + (b:ℝ) := by linarith [H.right,H.nonneg]
  field_simp
  linarith only [mul_le_mul_of_nonpos_left H.right ht]

theorem Window.pos {s a b} (H : Window s a b) {t : ℝ} (ht : 0 ≤ t) :
    affine 5664 (32-a) t ≤ potential s t := by
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (le_max_right (-t/(1+s)) (t/(1-s))) (by norm_num : (0:ℝ) ≤ 17.7)) 21.3)
  unfold affine
  refine sub_le_sub_right ?_ _
  push_cast
  have hp := sub_pos.mpr H.lt
  have hp' : 0 < 32 - (a:ℝ) := by linarith [H.left,H.lt]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left H.left ht]

theorem single {s a b} (H : Window s a b) {f : ℝ → ℝ} (hf : LocalAC f)
    (hi : Integrable (density s f)) {x y p q r : ℤ} (h : tile a b x y p q r = true) :
    val p * f (val x)^2 + (∫ t in val x..val y, density s f t) ≥ val r * f (val y)^2 := by
  simp only [tile,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  let F := field (val x) (val y) (val p) (val q) (val r)
  have hxy := val_lt h.1
  have hF : ContDiff ℝ 1 F := by unfold F field beta; fun_prop
  have hR (t) (ht : t ∈ Icc (val x) (val y)) :
      deriv F t + F t ^ 2 ≤ potential s t := by
    rcases h.2 with ⟨hy,hb⟩|⟨hx,hb⟩
    · exact (riccati h.1 hb ht).trans (H.neg (ht.2.trans (by
        unfold val; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hy) (by norm_num))))
    · exact (riccati h.1 hb ht).trans (H.pos (le_trans (by
        unfold val; exact div_nonneg (by exact_mod_cast hx) (by norm_num)) ht.1))
  have ha := hf (val x) (val y)
  have hG : AbsolutelyContinuousOnInterval (fun t => F t * (f t*f t)) (val x) (val y) :=
    hF.contDiffOn.absolutelyContinuousOnInterval.fun_mul (ha.fun_mul ha)
  have hbound : (∫ t in val x..val y, deriv (fun t => F t * (f t*f t)) t) ≤
      ∫ t in val x..val y, density s f t := by
    apply intervalIntegral.integral_mono_ae_restrict hxy.le hG.intervalIntegrable_deriv
      hi.intervalIntegrable
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ha.ae_differentiableAt] with t ht hmem
    rw [uIcc_of_le hxy.le] at ht
    have hd := (ht hmem).hasDerivAt
    have he := ((hF.differentiable (by norm_num) t).hasDerivAt.fun_mul (hd.fun_mul hd)).deriv
    change deriv (fun t => F t * (f t*f t)) t ≤ density s f t
    rw [he,density]
    linarith only [sq_nonneg (deriv f t - F t * f t),
      mul_le_mul_of_nonneg_right (hR t hmem) (sq_nonneg (f t))]
  have hl : F (val x) = val p := by simp [F,field,beta]
  have hu : F (val y) = val r := by simp [F,field,beta,(sub_pos.mpr hxy).ne']
  rw [hG.integral_deriv_eq_sub,hl,hu] at hbound
  linarith

theorem accumulate {s a b} (H : Window s a b) {f : ℝ → ℝ} (hf : LocalAC f)
    (hi : Integrable (density s f)) {x z p : ℤ} {j : Bool} {ws : List ℕ}
    (h : chain a b z j x p ws = true) (hend : j = true ∨ f (val z) = 0) :
    0 ≤ val p * f (val x)^2 + (∫ t in val x..val z, density s f t) := by
  induction ws generalizing x p with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,hp⟩ := h
    rcases hend with hj|hz
    · simp [hj] at hp
      have : 0 ≤ val p := by unfold val; exact div_nonneg (by exact_mod_cast hp) (by norm_num)
      simp only [intervalIntegral.integral_same,add_zero]
      positivity
    · simp [hz]
  | cons w ws ih =>
    simp only [chain,Bool.and_eq_true] at h
    have h₁ := single H hf hi h.1
    have h₂ := ih h.2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := val (endX w)) hi.intervalIntegrable hi.intervalIntegrable]
    linarith

end TriangleSimplicity.Barrier
