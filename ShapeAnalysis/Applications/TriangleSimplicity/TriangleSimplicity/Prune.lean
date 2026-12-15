import TriangleSimplicity.Short
import TriangleSimplicity.Disks

/-! Convexity and exact tests for discarding complete cells. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle
namespace TriangleSimplicity.Prune
open Grid
open Disks (disk)

def inside (d l x s : ℕ) : Bool :=
  decide (10000*(4*(x*s)^2+(4*x^2+(d+1)*D^2)*D^2) ≤
    4*l*x*s*D^2 + 40000*x*D^3)

def four (d l x z a b : ℕ) : Bool :=
  inside d l x a && inside d l x b && inside d l z a && inside d l z b

def skip (a b i j : ℕ) : Bool :=
  decide (D^4 < i*i*(D*D+a*a)) || four 3 17564 i j a b || four 1 10086 i j a b ||
    decide (10000*j*b ≤ 3247*D^2)

theorem test {d l x s} (h : inside d l x s) :
    disk (d/4) (l/10000) (coord x) (coord x * coord s) := by
  simp only [inside,decide_eq_true_eq] at h
  have hn : 10000*((4:ℝ)*(x*s)^2+(4*(x:ℝ)^2+(d+1)*(D:ℝ)^2)*D^2) ≤
      4*l*x*s*(D:ℝ)^2 + 40000*x*(D:ℝ)^3 := by exact_mod_cast h
  have hd : 0 < (D:ℝ) := by norm_num [D]
  unfold disk coord
  field_simp
  linarith only [hn]

theorem between {u v t z A B : ℝ} (hz : 0 ≤ z) (hu : u ≤ t) (hv : t ≤ v)
    (h₀ : z*u^2+A*u+B ≤ 0) (h₁ : z*v^2+A*v+B ≤ 0) :
    z*t^2+A*t+B ≤ 0 := by
  rcases hu.eq_or_lt with rfl|h
  · exact h₀
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h.trans_le hv))
  have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) h₀
  have b := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h₁
  have c := mul_nonneg hz (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu))
  linarith only [a,b,c,mul_nonneg (sub_nonneg.mpr (hu.trans hv)) c]

theorem whole {d l i j a b} {x s : ℝ} (h : four d l i j a b)
    (hi : coord i ≤ x) (hj : x ≤ coord j) (ha : coord a ≤ s) (hb : s ≤ coord b) :
    disk (d/4) (l/10000) x (x*s) := by
  simp only [four,Bool.and_eq_true] at h
  have r (k) (h₀ : inside d l k a) (h₁ : inside d l k b) :
      disk (d/4) (l/10000) (coord k) (coord k*s) := by
    have G := test h₀
    have H := test h₁
    unfold disk at *
    have e := between (A := -(l/10000)*coord k) (B := (coord k-1/2)^2+d/4)
      (sq_nonneg (coord k)) ha hb (by linarith only [G]) (by linarith only [H])
    linarith only [e]
  have g := r i h.1.1.1 h.1.1.2
  have f := r j h.1.2 h.2
  unfold disk at *
  have e := between (z := s^2+1) (A := -1-l/10000*s) (B := 1/4+d/4) (by positivity)
    hi hj (by linarith only [g]) (by linarith only [f])
  linarith only [e]

theorem skip_sound {T x s} (p : Chart T x (x*s))
    {a b i j} (hi : coord i ≤ x) (hj : x ≤ coord j) (ha : coord a ≤ s) (hb : s ≤ coord b)
    (h : skip a b i j) : SimpleSecond T := by
  simp only [skip,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · have e : (1:ℝ) < coord i ^ 2 * (1+coord a ^ 2) := by
      have t : (D:ℝ)^4 < i*i*((D:ℝ)*D+a*a) := by exact_mod_cast h
      have hd : 0 < (D:ℝ) := by norm_num [D]
      unfold coord; field_simp; linarith only [t]
    have ht := mul_le_mul (pow_le_pow_left₀ (show 0 ≤ coord i by unfold coord; positivity) hi 2)
      (add_le_add_right (pow_le_pow_left₀ (show 0 ≤ coord a by unfold coord; positivity) ha 2) 1)
      (by positivity) (sq_nonneg x)
    exfalso; linarith only [e,ht,p.disk]
  · apply Disks.equi p
    convert whole h hi hj ha hb using 1 <;> norm_num
  · apply Disks.right p
    convert whole h hi hj ha hb using 1 <;> norm_num
  apply simple_band p
  have ht : 0 ≤ s := le_trans (by unfold coord; positivity) ha
  apply le_trans (mul_le_mul hj hb ht (by unfold coord; positivity))
  have he : 10000*(j:ℝ)*b ≤ 3247*(D:ℝ)^2 := by exact_mod_cast h
  have hd : 0 < (D:ℝ) := by norm_num [D]
  unfold coord
  field_simp
  linarith only [he]

end TriangleSimplicity.Prune
