import TriangleSimplicity.Ritz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! From the integer dot products to actual integrals of the trial polynomials. -/
noncomputable section
open MeasureTheory
namespace TriangleSimplicity.Ritz

abbrev Terms := List (ℤ × ℕ)
def series (l : Terms) (x : ℝ) := (l.map fun z => (z.1:ℝ)*x^z.2).sum
def eval (p : Poly) := series (p.zipIdx 0)

@[simp] theorem series_nil (x : ℝ) : series [] x = 0 := rfl
@[simp] theorem series_cons (a : ℤ) (i : ℕ) (l : Terms) (x : ℝ) :
    series ((a,i)::l) x = a*x^i + series l x := by simp [series]

@[fun_prop] theorem continuous_series (l : Terms) : Continuous (series l) := by
  induction l with
  | nil => exact continuous_const
  | cons z l ih =>
    obtain ⟨a,i⟩ := z
    simp only [show series ((a,i)::l) = fun x => a*x^i + series l x by ext; simp]
    fun_prop

@[fun_prop] theorem continuous_eval (p : Poly) : Continuous (eval p) := continuous_series _

theorem eval_cons (a : ℤ) (p : Poly) (x : ℝ) :
    eval (a::p) x = a + x * eval p x := by
  simp only [eval,List.zipIdx_cons,series_cons,pow_zero,mul_one]
  congr 1
  rw [List.zipIdx_succ]
  unfold series
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 2
  funext z; rcases z with ⟨m,n⟩
  simp [pow_succ]; ring

theorem taper_eval (p : Poly) (x : ℝ) :
    eval (taper p) x = (10000-2802*x)*eval p x := by
  have h (f g : Poly) (he : f.length = g.length) :
      eval (List.zipWith (fun a b => 10000*a-2802*b) f g) x =
      10000*eval f x-2802*eval g x := by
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
  rw [taper,h _ _ (by simp),h0,eval_cons]
  push_cast; ring

private theorem diff_aux (l : Terms) (x : ℝ) :
    HasDerivAt (series l) ((l.map fun z => (z.1:ℝ)*z.2*x^(z.2-1)).sum) x := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons z l ih =>
    obtain ⟨a,i⟩ := z
    convert! (((hasDerivAt_id' x).fun_pow i).const_mul (a:ℝ)).add ih using 1
    · simp; ring

theorem derivative (p : Poly) (x : ℝ) : HasDerivAt (eval p) (eval (deriv p) x) x := by
  suffices eval (deriv p) x =
      ((p.zipIdx 0).map fun z => (z.1:ℝ)*z.2*x^(z.2-1)).sum by
    rw [this]; exact diff_aux _ _
  cases p with
  | nil => rfl
  | cons a l =>
    simp only [eval,deriv,List.zipIdx_cons,List.map_cons,List.drop_succ_cons,List.drop_zero,
      List.sum_cons,Nat.cast_zero,mul_zero,zero_mul,zero_add]
    have aux (ys : Poly) (n : ℕ) :
        series (((ys.zipIdx (n+1)).map (fun z => z.1 * (z.2:ℤ))).zipIdx n) x =
        ((ys.zipIdx (n+1)).map fun z => (z.1:ℝ)*z.2*x^(z.2-1)).sum := by
      induction ys generalizing n with
      | nil => rfl
      | cons b ys ih =>
        simp only [List.zipIdx_cons,List.map_cons,series_cons,List.sum_cons,ih]
        push_cast; simp
    exact aux l 0

private theorem divisor (n : ℕ) (h : n < 23) :
    (↑(W / ((n+1:ℕ):ℤ)):ℝ) = W * (∫ x : ℝ in 0..1, x^n) := by
  have hd : ((n+1:ℕ):ℤ) ∣ W := by
    have hall : ∀ i : Fin 23, ((i.val+1:ℕ):ℤ) ∣ W := by decide +kernel
    exact hall ⟨n,h⟩
  rw [integral_pow,one_pow,zero_pow (by omega),sub_zero, ← mul_div_assoc,mul_one,
    eq_div_iff (by positivity)]
  simpa using (Int.cast_inj (α := ℝ)).mpr (Int.ediv_mul_cancel hd)

private theorem inner_moment (q : Terms) (i k : ℕ)
    (h : ∀ z ∈ q, i+z.2+k < 23) :
    (↑((q.map fun z => z.1 * (W / ((i+z.2+k+1:ℕ):ℤ))).sum):ℝ) =
      W * ∫ x in (0:ℝ)..1, x^(i+k)*series q x := by
  induction q with
  | nil => simp
  | cons z q ih =>
    obtain ⟨a,j⟩ := z
    rw [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,divisor _ (h _ List.mem_cons_self),
      ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    have he (x : ℝ) : x^(i+k) * series ((a,j)::q) x =
        a*x^(i+j+k) + x^(i+k)*series q x := by
      rw [series_cons]; simp only [pow_add]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul]
    ring

private theorem outer_moment (p q : Terms) (k : ℕ)
    (h : ∀ z ∈ p, ∀ t ∈ q, z.2+t.2+k < 23) :
    (↑((p.map fun u => u.1 * (q.map fun v => v.1 * (W / ((u.2+v.2+k+1:ℕ):ℤ))).sum).sum):ℝ) =
      W * ∫ x in (0:ℝ)..1, x^k*series p x*series q x := by
  induction p with
  | nil => simp
  | cons z p ih =>
    obtain ⟨a,i⟩ := z
    rw [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      inner_moment _ _ _ (h _ List.mem_cons_self),ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    have he (x : ℝ) : x^k * series ((a,i)::p) x * series q x =
        a*(x^(i+k)*series q x) + x^k*series p x*series q x := by
      rw [series_cons,pow_add]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul]
    ring

theorem moment_eq (p q : Poly) (k : ℕ) (h : p.length+q.length+k ≤ 24) :
    (moment p q k : ℝ) = W * ∫ x in (0:ℝ)..1, x^k*eval p x*eval q x := by
  apply outer_moment
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb
  have h₁ := (List.mem_zipIdx ha).2.1
  have h₂ := (List.mem_zipIdx hb).2.1
  dsimp; omega

end TriangleSimplicity.Ritz
