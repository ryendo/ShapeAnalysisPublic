import TriangleSimplicity.BarrierCheck
import TriangleSimplicity.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open Set MeasureTheory
namespace TriangleSimplicity.Barrier

def weight (s t : ℝ) := max (-t/(1+s)) (t/(1-s))
def LocalAC (f : ℝ → ℝ) : Prop := ∀ a b, AbsolutelyContinuousOnInterval f a b

def val (x : ℤ) := (x:ℝ)/100000000
def affine (k m : ℤ) (x : ℝ) := (k:ℝ)*x/(10*m) - 21.3
def beta (a b c t : ℝ) := (1-t)^2*a + 2*t*(1-t)*b + t^2*c

theorem val_lt {x y : ℤ} (h : x < y) : val x < val y :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

private theorem beta_square {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (p q r : ℝ) :
    beta p q r t ^ 2 ≤ beta (p^2) (q^2) (r^2) t := by
  have h := sub_nonneg.mpr ht.2
  have ht' := ht.1
  unfold beta
  linarith only [show 0 ≤ 2*t*(1-t)^3*(p-q)^2 by positivity,
    show 0 ≤ t^2*(1-t)^2*(p-r)^2 by positivity,
    show 0 ≤ 2*t^3*(1-t)*(q-r)^2 by positivity]

theorem polar_bound {p q r a b t A B : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₀ : a+p^2 ≤ A) (h₁ : a+b+2*q^2 ≤ A+B) (h₂ : b+r^2 ≤ B) :
    (1-t)*a+t*b+beta p q r t ^ 2 ≤ (1-t)*A+t*B := by
  have hu := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have H := beta_square ht p q r
  unfold beta at H ⊢
  linarith only [H,mul_le_mul_of_nonneg_left h₀ (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)]

theorem corners {k m x y p q r : ℤ} (hxy : x < y) (h : tests k m x y p q r = true) :
    let a := 2*(val q-val p)/(val y-val x)
    let b := 2*(val r-val q)/(val y-val x)
    a + val p ^ 2 ≤ affine k m (val x) ∧
    a + b + 2*val q ^ 2 ≤ affine k m (val x) + affine k m (val y) ∧
    b + val r ^ 2 ≤ affine k m (val y) := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq,P] at h
  obtain ⟨⟨⟨hm,h₀⟩,h₁⟩,h₂⟩ := h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < (y:ℝ)-x := sub_pos.mpr (by exact_mod_cast hxy)
  dsimp only [val,affine]
  rw [← sub_div, ← sub_div, ← sub_div]
  refine ⟨?_,?_,?_⟩
  · have a := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h₀)
    push_cast at a
    field_simp; linarith only [a]
  · have a := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h₁)
    push_cast at a
    field_simp; linarith only [a]
  · have a := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h₂)
    push_cast at a
    field_simp; linarith only [a]

def field (x y p q r t : ℝ) := beta p q r ((t-x)/(y-x))

theorem field_deriv (x y p q r t : ℝ) :
    let u := (t-x)/(y-x)
    HasDerivAt (field x y p q r)
      ((1-u)*(2*(q-p)/(y-x)) + u*(2*(r-q)/(y-x))) t := by
  have a := ((hasDerivAt_id' t).sub_const x).div_const (y-x)
  have b := a.const_sub 1
  convert! ((((b.fun_pow 2).mul_const p).add
    (((a.const_mul 2).fun_mul b).mul_const q)).add ((a.fun_pow 2).mul_const r)) using 1
  norm_num; ring

theorem riccati {k m x y p q r : ℤ} (hxy : x < y) (h : tests k m x y p q r = true)
    {t : ℝ} (ht : t ∈ Icc (val x) (val y)) :
    let f := field (val x) (val y) (val p) (val q) (val r)
    deriv f t + f t ^ 2 ≤ affine k m t := by
  let u := (t-val x)/(val y-val x)
  have hd := sub_pos.mpr (val_lt hxy)
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,(div_le_one hd).mpr (sub_le_sub_right ht.2 _)⟩
  obtain ⟨ha,hb,hc⟩ := corners hxy h
  have he : (1-u)*affine k m (val x) + u*affine k m (val y) = affine k m t := by
    have hx : u*(val y-val x) = t-val x := div_mul_cancel₀ _ hd.ne'
    unfold affine
    linear_combination ((k:ℝ)/(10*m))*hx
  dsimp only
  rw [(field_deriv _ _ _ _ _ _).deriv, ← he]
  exact polar_bound hu ha hb hc

end TriangleSimplicity.Barrier
