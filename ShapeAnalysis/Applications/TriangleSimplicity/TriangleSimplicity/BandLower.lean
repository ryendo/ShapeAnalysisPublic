import TriangleSimplicity.BandStep
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Barrier Slices Collapse SpectralGeometry SpectralGeometry.Sobolev
variable {s : Spec} {T : Triangle} {x y : ℝ} {a b : ℤ}

structure Range (u : ℝ) (a b : ℤ) : Prop where
  nonneg : 0 ≤ u
  lt : u < 1
  left : (a:ℝ) ≤ 64*u
  right : 64*u ≤ (b:ℝ)

private theorem choose_window {spec : Spec} {s : ℝ} (hs : 0 ≤ s) (ht : s < 1)
    {L : List Run} {a : ℤ} (hl : (a:ℝ) ≤ 64*s) (hc : cover spec a L = true) :
    ∃ v, Range s v.a v.b ∧ valid spec v = true := by
  induction L generalizing a with
  | nil =>
    simp [cover] at hc
    subst a; norm_num at hl; linarith
  | cons v L ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_total (64*s) (v.b:ℝ) with h|h
    · exact ⟨v,⟨hs,ht,hc.1.1 ▸ hl,h⟩,hc.1.2⟩
    exact ih h hc.2


private theorem pos_side {u t : ℝ} (H : Range u a b) {l : ℤ}
    (hl : 0 ≤ l) (ht : val l ≤ t) :
    ((64*l:ℤ):ℝ)/(↑(P*(64-a):ℤ)) ≤ weight u t := by
  apply le_trans _ (le_max_right _ _)
  have hp : 0 < 1-u := by linarith [H.lt]
  have hp' : 0 < 64-(a:ℝ) := by linarith [H.left,H.lt]
  have hn : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  unfold P
  push_cast
  unfold val at ht
  apply le_trans _ (div_le_div_of_nonneg_right ht hp.le)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left H.left hn]

private theorem compare (p : Chart T x y) (hs : Active s (delta y))
    (H : Range (2*x-1) a b) (f : Test (domain T)) :
    Bounds s a b (project x y f) (slice x y (defect s.L y f)) := by
  intro l r v e t ht hu
  simp only [side,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨hr,h⟩|⟨hl,h⟩
  · apply slice_floor p hs h (by omega) _ f
    unfold z weight
    apply le_trans _ (le_max_left _ _)
    have hp : 0 < 1+(2*x-1) := by linarith [H.nonneg]
    have hp' : 0 < 64+(b:ℝ) := by linarith [H.right,H.nonneg]
    have hn : (r:ℝ) ≤ 0 := by exact_mod_cast hr
    apply le_trans _ (div_le_div_of_nonneg_right (neg_le_neg (ht hr)) hp.le)
    unfold P val
    push_cast
    field_simp
    linarith only [mul_le_mul_of_nonpos_left H.right hn]
  exact slice_floor p hs h (by omega) (pos_side H hl (hu hl)) f

private theorem vanished (p : Chart T x y) (hs : Active s (delta y))
    (H : Range (2*x-1) a b) (f : Test (domain T)) {r : ℤ} (hr : 0 < r)
    (he : 1000*(P*(64-a)) ≤ s.lo*(64*r)) :
    project x y f (val r) = 0 := by
  have hn : 0 < ((P*(64-a):ℤ):ℝ) := by
    unfold P
    push_cast
    have : 0 < 64-(a:ℝ) := by linarith [H.left,H.lt]
    positivity
  have hk : 1 ≤ delta y*z x (val r) := by
    apply le_trans _ (mul_le_mul hs.lo (pos_side H hr.le le_rfl)
      (div_nonneg (by exact_mod_cast (show (0:ℤ) ≤ 64*r by omega)) hn.le) hs.pos.le)
    rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
    have hh := (Int.cast_le (R := ℝ)).mpr he
    push_cast at hh ⊢
    linarith
  have hu (w : ℝ) : u x y f (val r) w = 0 := by
    apply (off x y f (r := val r) (v := w) ?_).1
    intro h
    linarith [(inside p h).1,(inside p h).2.1]
  simp [project,Fibre.component,Fibre.coeff,hu]

theorem third (p : Chart T x y) (hs : Active s (delta y))
    {L : List Run} (ok : cover s 0 L) : threshold y s.L ≤ eigenvalue T 3 := by
  have hh : 0 ≤ 2*x-1 := by linarith [p.half]
  obtain ⟨v,H,hv⟩ := choose_window hh (by linarith [p.lt_one]) (by norm_num; linarith) ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨ha,hl⟩,hr⟩,h₁⟩,h₂⟩,h₃⟩ := hv
  have hl' := ha.2.2.2.1
  have hr' := ha.2.2.2.2
  have hlr := (val_lt (lt_trans hl' hr')).le
  refine smooth_lower ((evaluate T x y (val v.c)).prod (evaluate T x y (val v.d))) ?_ ?_
  · rw [Module.finrank_prod]; norm_num
  intro f hf
  let g := project x y f
  let J := slice x y (defect s.L y f)
  have hfc : g (val v.c) = 0 := congrArg Prod.fst hf
  have hfd : g (val v.d) = 0 := congrArg Prod.snd hf
  have hc : Bounds s v.a v.b g J := compare p hs H f
  have hgr : LocalAC g := proj_ac x y f
  have hi : Integrable J := integrable_slice p (defect_cont s.L y f) (defect_off s.L y f)
  have a := accumulate hc hgr hi h₁ (.inr hfc) (fun _ => hfc)
  have b := accumulate hc hgr hi h₂ (.inr hfd) (fun _ => hfd)
  have c := accumulate hc hgr hi h₃ (.inl rfl) (vanished p hs H f hr')
  apply unscale s.L p f
  change 0 ≤ ∫ t, J t
  simp only [hfc,hfd,show val 0 = 0 by norm_num [val],zero_pow (by decide : 2 ≠ 0),
    zero_mul,mul_zero,zero_add] at a b c
  have mid : 0 ≤ ∫ t in Ioc (val v.l) (val v.r), J t := by
    rw [← intervalIntegral.integral_of_le hlr,
      ← intervalIntegral.integral_add_adjacent_intervals (b := val v.d)
        hi.intervalIntegrable hi.intervalIntegrable,
      ← intervalIntegral.integral_add_adjacent_intervals (a := val v.l) (b := val v.c) (c := val v.d)
        hi.intervalIntegrable hi.intervalIntegrable]
    exact add_nonneg (add_nonneg a b) c
  rw [← integral_add_compl (measurableSet_Ioc (a := val v.l) (b := val v.r)) hi]
  refine add_nonneg mid (setIntegral_nonneg measurableSet_Ioc.compl ?_)
  intro t ht
  have ht' : t ∉ Ioc (val v.l) (val v.r) := ht
  by_cases hx : val v.l < t
  · have he := hc hr t (by omega) (fun _ => le_of_not_ge fun h => ht' ⟨hx,h⟩)
    exact (sq_nonneg (deriv g t)).trans (by simpa [V] using he : deriv g t ^ 2 ≤ J t)
  have he := hc hl t (fun _ => le_of_not_gt hx) (by omega)
  exact (sq_nonneg _).trans (by simpa [V] using he : deriv g t ^ 2 ≤ J t)

end TriangleSimplicity.Band
