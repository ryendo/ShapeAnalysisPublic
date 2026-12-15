import TriangleSimplicity.BandFibre
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Barrier
variable {s : Spec} {x y p q r v a b : ℤ} {f J : ℝ → ℝ}

private theorem ric (h : step x y p q r v) {t : ℝ} (ht : t ∈ Icc (val x) (val y)) :
    let F := field (val x) (val y) (val p) (val q) (val r)
    deriv F t + F t ^ 2 ≤ V v := by
  have h := of_decide_eq_true h
  unfold P at h
  obtain ⟨hxy,h₀,h₁,h₂⟩ := h
  let u := (t-val x)/(val y-val x)
  have hd := sub_pos.mpr (val_lt hxy)
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,(div_le_one hd).mpr (sub_le_sub_right ht.2 _)⟩
  have he : (1-u)*V v + u*V v = V v := by ring
  dsimp only
  rw [(field_deriv _ _ _ _ _ _).deriv, ← he]
  apply polar_bound hu
  all_goals
    have hw : 0 < (y:ℝ)-x := sub_pos.mpr (by exact_mod_cast hxy)
    unfold val V
    simp only [← sub_div]
  · have a := (Int.cast_le (R := ℝ)).mpr h₀
    push_cast at a
    field_simp; linarith only [a]
  · have a := (Int.cast_le (R := ℝ)).mpr h₁
    push_cast at a
    field_simp; linarith only [a]
  · have a := (Int.cast_le (R := ℝ)).mpr h₂
    push_cast at a
    field_simp; linarith only [a]

def Bounds (s : Spec) (a b : ℤ) (f J : ℝ → ℝ) : Prop :=
  ∀ {x y v : ℤ}, side s a b x y v → ∀ t,
    (y ≤ 0 → t ≤ val y) → (0 ≤ x → val x ≤ t) →
    deriv f t ^ 2 + V v * f t ^ 2 ≤ J t

theorem single (H : Bounds s a b f J) (hf : LocalAC f) (hi : Integrable J)
    (hside : side s a b x y v) (h : step x y p q r v) :
    val p * f (val x)^2 + (∫ t in val x..val y, J t) ≥ val r * f (val y)^2 := by
  let F := field (val x) (val y) (val p) (val q) (val r)
  have hxy := val_lt (of_decide_eq_true h).1
  have hF : ContDiff ℝ 1 F := by unfold F field beta; fun_prop
  have ha := hf (val x) (val y)
  have hG : AbsolutelyContinuousOnInterval (fun t => F t * (f t*f t)) (val x) (val y) :=
    hF.contDiffOn.absolutelyContinuousOnInterval.fun_mul (ha.fun_mul ha)
  have hbound : (∫ t in val x..val y, deriv (fun t => F t * (f t*f t)) t) ≤
      ∫ t in val x..val y, J t := by
    apply intervalIntegral.integral_mono_ae_restrict hxy.le hG.intervalIntegrable_deriv
      hi.intervalIntegrable
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ha.ae_differentiableAt] with t ht hmem
    rw [uIcc_of_le hxy.le] at ht
    have hd := (ht hmem).hasDerivAt
    have he := ((hF.differentiable (by norm_num) t).hasDerivAt.fun_mul (hd.fun_mul hd)).deriv
    change deriv (fun t => F t * (f t*f t)) t ≤ J t
    rw [he]
    have hR : deriv F t + F t^2 ≤ V v := ric h hmem
    apply le_trans _ (H hside t (fun _ => hmem.2) (fun _ => hmem.1))
    linarith only [sq_nonneg (deriv f t - F t * f t),
      mul_le_mul_of_nonneg_right hR (sq_nonneg (f t))]
  have hl : F (val x) = val p := by simp [F,field,beta]
  have hu : F (val y) = val r := by simp [F,field,beta,(sub_pos.mpr hxy).ne']
  rw [hG.integral_deriv_eq_sub,hl,hu] at hbound
  linarith


theorem accumulate (H : Bounds s a b f J) (hf : LocalAC f) (hi : Integrable J)
    {z : ℤ} {j : Bool} {ws : List ℕ} (h : chain s a b z j x p ws)
    (hend : j = true ∨ f (val z) = 0)
    (outside : 1000*(P*(64-a)) ≤ s.lo*(64*z) → f (val z) = 0) :
    0 ≤ val p * f (val x)^2 + (∫ t in val x..val z, J t) := by
  induction ws generalizing x p with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,hp⟩ := h
    rcases hend with hj|hz
    · simp [hj] at hp
      rcases hp with hp|hp
      · have : 0 ≤ val p := by unfold val; exact div_nonneg (by exact_mod_cast hp) (by norm_num)
        simp only [intervalIntegral.integral_same,add_zero]
        positivity
      · simp [outside hp]
    · simp [hz]
  | cons w ws ih =>
    simp only [chain,Bool.and_eq_true] at h
    have h₁ := single H hf hi h.1.1 h.1.2
    have h₂ := ih h.2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := val (endX (w/Barrier.scale))) hi.intervalIntegrable hi.intervalIntegrable]
    linarith

end TriangleSimplicity.Band
