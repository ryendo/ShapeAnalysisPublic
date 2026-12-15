import TriangleSimplicity.Wings

/-! Check the rank at two interior points, including the last patch where
both trials vanish at the peak. -/
noncomputable section
namespace TriangleSimplicity.Ritz

def scaled (k : ℤ) : Poly → ℤ
  | [] => 0
  | a::as => a*k^as.length + scaled k as

theorem sample (p : Poly) {k : ℤ} (h : 0 < k) :
    (scaled k p : ℝ) = (k:ℝ)^p.length / k * eval p (1/k) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast h
  induction p with
  | nil => simp [scaled,eval]
  | cons a p ih =>
    rw [scaled,eval_cons,Int.cast_add,Int.cast_mul,Int.cast_pow,ih,List.length_cons,pow_succ]
    field_simp

def independent (p : Pair) : Bool :=
  decide (scaled 2 p.f * scaled 4 p.g ≠ scaled 4 p.f * scaled 2 p.g)

theorem rank_checked : pieces.all (fun p => independent p.left) = true := by decide +kernel

theorem rank {p : Patch} (hp : p ∈ pieces) {u v : ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, trial p.left u v t = 0) : u = 0 ∧ v = 0 := by
  have hi := List.all_eq_true.mp rank_checked p hp
  simp only [independent,decide_eq_true_eq] at hi
  have he : (scaled 2 p.left.f:ℝ)*scaled 4 p.left.g ≠
      (scaled 4 p.left.f:ℝ)*scaled 2 p.left.g := by exact_mod_cast hi
  have lengths : pieces.all (fun q => decide (q.left.f.length = q.left.g.length)) = true := by
    decide +kernel
  have hl : p.left.f.length = p.left.g.length :=
    of_decide_eq_true (List.all_eq_true.mp lengths p hp)
  have eq (k : ℤ) (hk : 0 < k) (ht : (1:ℝ)/k ∈ Set.Ioo (0:ℝ) 1)
      (hc : 10000-2802*((1:ℝ)/k) ≠ 0) :
      (scaled k p.left.f:ℝ)*u+(scaled k p.left.g:ℝ)*v = 0 := by
    have e := h _ ht
    rw [trial_eval] at e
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

end TriangleSimplicity.Ritz
