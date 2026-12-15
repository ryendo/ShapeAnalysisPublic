import TriangleSimplicity.BandRitz
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Ritz
theorem coat_eval (p : Poly) (x : ℝ) :
    eval (coat p) x = (4-3*x)*eval p x := by
  have h (f g : Poly) (he : f.length = g.length) :
      eval (List.zipWith (fun a b => 4*a-3*b) f g) x =
      4*eval f x-3*eval g x := by
    induction f generalizing g with
    | nil => cases g <;> simp [eval] at *
    | cons a p ih =>
      cases g with
      | nil => simp at he
      | cons b q =>
        simp only [List.length_cons,Nat.succ.injEq] at he
        rw [List.zipWith_cons_cons,eval_cons,eval_cons,eval_cons,ih q he]
        push_cast; ring
  have h0 (f : Poly) : eval (f ++ [0]) x = eval f x := by
    induction f with
    | nil => simp [eval_cons,show eval [] x = 0 from rfl]
    | cons a p ih => rw [List.cons_append,eval_cons,eval_cons,ih]
  rw [coat,h _ _ (by simp),h0,eval_cons]
  push_cast; ring

def shape (a : Pair) (u v : ℝ) := blend (a.map coat) u v

theorem shape_eval (a : Pair) (u v x : ℝ) :
    shape a u v x = (4-3*x)*blend a u v x := by
  simp only [shape,blend,Pair.map,coat_eval]; ring

theorem shape_derivative (a : Pair) (u v : ℝ) :
    _root_.deriv (shape a u v) = blend ((a.map coat).map Ritz.deriv) u v := by
  funext x
  exact (((derivative (coat a.f) x).const_mul u).add
    ((derivative (coat a.g) x).const_mul v)).deriv

theorem rank {p : Patch} {S : Spec} (hp : good S p) {u v : ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, shape p.left u v t = 0) : u = 0 ∧ v = 0 := by
  simp only [good,Bool.and_eq_true] at hp
  have hi := hp.1.1.2
  simp only [independent,decide_eq_true_eq] at hi
  have he : (scaled 2 p.left.f:ℝ)*scaled 4 p.left.g ≠
      (scaled 4 p.left.f:ℝ)*scaled 2 p.left.g := by exact_mod_cast hi
  have hl : p.left.f.length = p.left.g.length :=
    (joins hp.1.1.1.1).1.trans (joins hp.1.1.1.2).1.symm
  have eq (k : ℤ) (hk : 0 < k) (ht : (1:ℝ)/k ∈ Set.Ioo (0:ℝ) 1)
      (hc : 4-3*((1:ℝ)/k) ≠ 0) :
      (scaled k p.left.f:ℝ)*u+(scaled k p.left.g:ℝ)*v = 0 := by
    have e := h _ ht
    rw [shape_eval] at e
    rw [sample _ hk,sample _ hk,hl]
    have e' := (mul_eq_zero.mp e).resolve_left hc
    unfold blend at e'
    linear_combination ((k:ℝ)^p.left.g.length / k)*e'
  have a := eq 2 (by decide) (by norm_num) (by norm_num)
  have b := eq 4 (by decide) (by norm_num) (by norm_num)
  constructor
  · apply (mul_eq_zero.mp (show ((scaled 2 p.left.f:ℝ)*scaled 4 p.left.g -
        (scaled 4 p.left.f:ℝ)*scaled 2 p.left.g)*u = 0 by
      linear_combination (scaled 4 p.left.g:ℝ)*a - (scaled 2 p.left.g:ℝ)*b)).resolve_left
    exact sub_ne_zero.mpr he
  · apply (mul_eq_zero.mp (show ((scaled 2 p.left.f:ℝ)*scaled 4 p.left.g -
        (scaled 4 p.left.f:ℝ)*scaled 2 p.left.g)*v = 0 by
      linear_combination (scaled 2 p.left.f:ℝ)*b - (scaled 4 p.left.f:ℝ)*a)).resolve_left
    exact sub_ne_zero.mpr he


def kinetic (a : Pair) (u v : ℝ) :=
  power (_root_.deriv (shape a u v)) 0 + 31.86 * power (blend a u v) 0

def charge (S : Spec) (d : ℝ) (a : Pair) (l u v : ℝ) :=
  d^3 * (16/9 * kinetic a u v / l) +
    l * (9.87*(16*power (blend a u v) 0 - power (shape a u v) 0) -
         d*S.U*power (shape a u v) 0)

theorem cost_eq (S : Spec) (n : ℤ) {a : Pair} (ha : short a 11) (l u v : ℝ) :
    cost S n a l u v = 900000000000 * W * charge S (n/1000) a l u v := by
  have ht : short (a.map coat) 12 := by
    unfold short Pair.map coat; simp only [List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil]; unfold short at ha; omega
  have hd : short ((a.map coat).map Ritz.deriv) 11 := by
    unfold short Pair.map Ritz.deriv; simp only [List.length_drop,List.length_map,List.length_zipIdx]
    simp only [short,Pair.map] at ht; omega
  have H (p : Pair) (k : ℕ) {n : ℕ} (hp : short p n) (hk : n+n+k ≤ 24) :
      (W:ℝ) * power (blend p u v) k = form (massMatrix k p) u v :=
    (power_eq hp hk u v).symm
  have hs : form (gram (stiff n) a) u v =
      16*(n:ℝ)^3*(100*form (massMatrix 0 ((a.map coat).map Ritz.deriv)) u v +
      3186*form (massMatrix 0 a) u v) := by
    simp only [form,gram,stiff,massMatrix,Pair.map]; push_cast; ring
  have hj : form (gram (free S n) a) u v =
      90000000*(((S.b:ℝ)-1)*n*form (massMatrix 0 (a.map coat)) u v -
      98700*(16*form (massMatrix 0 a) u v - form (massMatrix 0 (a.map coat)) u v)) := by
    simp only [form,gram,free,massMatrix,Pair.map]; push_cast; ring
  rw [cost,hs,hj,charge,kinetic,shape_derivative,shape,← H _ 0 ht (by decide),
    ← H _ 0 hd (by decide),← H _ 0 ha (by decide)]
  unfold Spec.U
  ring

theorem power_nonneg (g : ℝ → ℝ) : 0 ≤ power g 0 := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  simp
  positivity

theorem kinetic_nonneg (a : Pair) (u v : ℝ) : 0 ≤ kinetic a u v :=
  add_nonneg (power_nonneg _) (mul_nonneg (by norm_num) (power_nonneg _))

private theorem interpolate {u v t z A B : ℝ} (hz : 0 ≤ z) (h : 0 ≤ u)
    (hu : u ≤ t) (hv : t ≤ v) (h₀ : z*u^3+A*u+B ≤ 0) (h₁ : z*v^3+A*v+B ≤ 0) :
    z*t^3+A*t+B ≤ 0 := by
  rcases hu.eq_or_lt with rfl|h'
  · exact h₀
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h'.trans_le hv))
  have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) h₀
  have b := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h₁
  have c := mul_nonneg hz (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu))
  have e := mul_nonneg (sub_nonneg.mpr (hu.trans hv)) c
  linarith only [a,b,mul_nonneg (show 0 ≤ u+v+t by linarith) e]

theorem bound {S : Spec} {d s : ℝ} (hd : Active S d) (hs : 0 ≤ s) (ht : s < 1)
    {p : Patch} (hp : good S p) (a : (p.lo:ℝ) ≤ 64*s) (b : 64*s ≤ p.hi) (u v : ℝ) :
    charge S d p.left (1+s) u v + charge S d p.right (1-s) u v ≤ 0 := by
  simp only [good,Bool.and_eq_true] at hp
  obtain ⟨l₁,r₁,_⟩ := joins hp.1.1.1.1
  obtain ⟨l₂,r₂,_⟩ := joins hp.1.1.1.2
  have endpt (n : ℤ) (hn : endpoint S n p) :
      charge S (n/1000) p.left (1+s) u v + charge S (n/1000) p.right (1-s) u v ≤ 0 := by
    have h := negative hn hs ht a b u v
    rw [cost_eq S n (a := p.left) ⟨l₁.le,l₂.le⟩,
      cost_eq S n (a := p.right) ⟨r₁.le,r₂.le⟩,← mul_add] at h
    exact nonpos_of_mul_nonpos_right h (by norm_num [W])
  have hlo : (0:ℝ) ≤ S.lo := by exact_mod_cast (of_decide_eq_true hd.ok).1
  have e := interpolate (z := 16/9 * kinetic p.left u v / (1+s) +
      16/9 * kinetic p.right u v / (1-s))
    (A := -(1+s)*S.U*power (shape p.left u v) 0 - (1-s)*S.U*power (shape p.right u v) 0)
    (B := (1+s)*(9.87*(16*power (blend p.left u v) 0-power (shape p.left u v) 0)) +
      (1-s)*(9.87*(16*power (blend p.right u v) 0-power (shape p.right u v) 0)))
    (by have := sub_pos.mpr ht; have := kinetic_nonneg p.left u v
        have := kinetic_nonneg p.right u v; positivity)
    (by positivity) hd.lo hd.hi
  have e₁ := endpt _ hp.1.2
  have e₂ := endpt _ hp.2
  unfold charge at *
  exact le_trans (le_of_eq (by ring)) (e (by linarith only [e₁]) (by linarith only [e₂]))

end TriangleSimplicity.Band
