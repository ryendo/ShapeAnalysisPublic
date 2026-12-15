import TriangleSimplicity.Barrier

/-! The one-dimensional estimate includes the two exterior half-lines. -/
noncomputable section
open Set MeasureTheory
namespace TriangleSimplicity.Barrier

private theorem choose_window {s : ℝ} (hs : 0 ≤ s) (ht : s < 1)
    {L : List Piece} {a : ℤ} (hl : (a:ℝ) ≤ 32*s) (hc : cover a L = true) :
    ∃ v, Window s v.lo v.hi ∧ valid v = true := by
  induction L generalizing a with
  | nil =>
    simp [cover] at hc
    subst a; norm_num at hl; linarith
  | cons v L ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_total (32*s) (v.hi:ℝ) with h|h
    · exact ⟨v,⟨hs,ht,hc.1.1 ▸ hl,h⟩,hc.1.2⟩
    exact ih h hc.2

private theorem exterior {s : ℝ} {v : Piece} (H : Window s v.lo v.hi)
    (hl : 32*v.l ≤ -2*P*(32+v.hi)) (hr : 2*P*(32-v.lo) ≤ 32*v.r)
    {t : ℝ} (ht : t ∉ Ioc (val v.l) (val v.r)) : 0 ≤ potential s t := by
  have he : 32*val v.l ≤ -2*(32+(v.hi:ℝ)) := by
    have h := (Int.cast_le (R := ℝ)).mpr hl
    unfold P at h; push_cast at h; unfold val; linarith
  have hf : 2*(32-(v.lo:ℝ)) ≤ 32*val v.r := by
    have h := (Int.cast_le (R := ℝ)).mpr hr
    unfold P at h; push_cast at h; unfold val; linarith
  have hu := H.nonneg
  have hw := H.lt
  have : 2 ≤ weight s t := by
    unfold weight
    by_cases h : val v.l < t
    · have h' := lt_of_not_ge (fun k => ht ⟨h,k⟩)
      apply le_trans _ (le_max_right _ _)
      rw [le_div_iff₀ (by linarith : 0 < 1-s)]
      linarith [H.left]
    · apply le_trans _ (le_max_left _ _)
      rw [le_div_iff₀ (by linarith : 0 < 1+s)]
      linarith [H.right]
  unfold potential; linarith

theorem two_zeros {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) :
    ∃ c d : ℝ, ∀ f : ℝ → ℝ, LocalAC f → Integrable (density s f) →
      f c = 0 → f d = 0 → 0 ≤ ∫ t, density s f t := by
  obtain ⟨v,H,hv⟩ := choose_window hs ht (by simp; positivity) checked
  simp only [valid,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hl⟩,hr⟩,h₁⟩,h₂⟩,h₃⟩ := hv
  have hl' := of_decide_eq_true hl
  have hr' := of_decide_eq_true hr
  have hlr : val v.l ≤ val v.r := by
    have hlo := of_decide_eq_true ha
    have hhi := of_decide_eq_true hc
    have hlt := of_decide_eq_true hb
    unfold P at hl' hr'
    exact (val_lt (show v.l < v.r by omega)).le
  refine ⟨val v.c,val v.d,fun f hf hi hfc hfd => ?_⟩
  have a := accumulate H hf hi h₁ (.inr hfc)
  have b := accumulate H hf hi h₂ (.inr hfd)
  have c := accumulate H hf hi h₃ (.inl rfl)
  simp only [hfc,hfd,show val 0 = 0 by norm_num [val],zero_pow (by decide : 2 ≠ 0),
    zero_mul,mul_zero,zero_add] at a b c
  have mid : 0 ≤ ∫ t in Ioc (val v.l) (val v.r), density s f t := by
    rw [← intervalIntegral.integral_of_le hlr,
      ← intervalIntegral.integral_add_adjacent_intervals (b := val v.d)
        hi.intervalIntegrable hi.intervalIntegrable,
      ← intervalIntegral.integral_add_adjacent_intervals (a := val v.l) (b := val v.c) (c := val v.d)
        hi.intervalIntegrable hi.intervalIntegrable]
    exact add_nonneg (add_nonneg a b) c
  rw [← integral_add_compl (measurableSet_Ioc (a := val v.l) (b := val v.r)) hi]
  refine add_nonneg mid (setIntegral_nonneg measurableSet_Ioc.compl ?_)
  intro t ht
  exact add_nonneg (sq_nonneg _) (mul_nonneg (exterior H hl' hr' ht) (sq_nonneg _))

def normSq (f : ℝ → ℝ) := ∫ t, f t ^ 2
def kinetic (f : ℝ → ℝ) := ∫ t, deriv f t ^ 2
def moment (s : ℝ) (f : ℝ → ℝ) := ∫ t, weight s t * f t ^ 2

structure Admissible (s : ℝ) (f : ℝ → ℝ) : Prop where
  ac : LocalAC f
  mass : Integrable (fun t => f t ^ 2)
  gradient : Integrable (fun t => deriv f t ^ 2)
  weighted : Integrable (fun t => weight s t * f t ^ 2)

/-- A uniform form estimate. No root counts, analyticity of eigenbranches,
or unproved assertion about Airy functions is required. -/
theorem coercive {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) :
    ∃ c d : ℝ, ∀ f, Admissible s f → f c = 0 → f d = 0 →
      21.3 * normSq f ≤ kinetic f + 17.7 * moment s f := by
  obtain ⟨c,d,H⟩ := two_zeros hs ht
  refine ⟨c,d,fun f hf hc hd => ?_⟩
  have e : density s f = fun t => (deriv f t^2 + 17.7*(weight s t*f t^2)) - 21.3*f t^2 := by
    funext t; unfold density potential; ring
  have hw := hf.weighted.const_mul (17.7:ℝ)
  have hm := hf.mass.const_mul (21.3:ℝ)
  have hi : Integrable (density s f) := by rw [e]; exact (hf.gradient.add hw).sub hm
  have h := H f hf.ac hi hc hd
  simp only [e] at h
  rw [integral_sub (μ := volume) (f := fun t => deriv f t ^ 2 + 17.7*(weight s t*f t^2)) (g := fun t => 21.3 * f t ^ 2) (hf.gradient.add hw) hm,integral_add hf.gradient hw,
    integral_const_mul,integral_const_mul] at h
  exact sub_nonneg.mp h

end TriangleSimplicity.Barrier
