import TriangleSimplicity.Phase

/-! Alternating exponentials and their three-term multiplication rule. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

def M (m n : ℕ) (a b : ℝ) := ph (m*a-n*b)
def D (m n : ℕ) (a b : ℝ) := Complex.I/2*(M m n a b - M m n b a)
def F (m n : ℕ) (q : Plane) :=
  D m n (A q) (C q) + D m n (B q) (A q) + D m n (C q) (B q)

theorem F_smooth (m n : ℕ) : ContDiff ℝ ∞ (F m n) := by
  unfold F D M
  have := ph_smooth
  fun_prop

@[simp] theorem zero_left (n : ℕ) (q) : F 0 n q = 0 := by
  simp [F,D,M]; ring
@[simp] theorem zero_right (m : ℕ) (q) : F m 0 q = 0 := by
  simp [F,D,M]; ring

theorem conj_F (m n : ℕ) (q) : conj (F m n q) = F n m q := by
  have hs (a b) : conj (M m n a b) = M n m b a := by
    rw [M,← ph_neg,M,neg_sub]
  simp only [F,D,map_add,map_mul,map_div₀,Complex.conj_I,map_ofNat,map_sub,hs]
  ring

theorem D_ground (a b) : D 1 1 a b = -↑(sin (a-b)) := by
  have s : M 1 1 a b = ph (a-b) := by simp [M]
  have t : M 1 1 b a = conj (ph (a-b)) := by simp [M,← ph_neg]
  rw [D,s,t]
  apply Complex.ext <;>
    simp only [div_eq_mul_inv,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,ph_im] <;> norm_num
  ring

theorem ground (q : Plane) : F 1 1 q = ↑(base q) := by
  have e : -sin (A q-C q) + -sin (B q-A q) + -sin (C q-B q) = base q := by
    have a : A q-C q = 3*z q+w q := by simp [A,C]; ring
    have b : B q-A q = -(2*w q) := by simp [A,B]; ring
    have c : C q-B q = -(3*z q-w q) := by simp [B,C]; ring
    rw [a,b,c,sin_neg,sin_neg,sin_add,sin_sub,sin_two_mul,base]
    linear_combination -2*sin (w q) * cos_sub_cos (3*z q) (w q)
  rw [F,D_ground,D_ground,D_ground,← e]
  push_cast
  rfl

private theorem step (q : Plane) (m n : ℕ) (a b c : ℝ)
    (hs : a+b+c = 0) (ht : tr q = ph a + ph b + ph c) :
    tr q * M (m+1) (n+1) a b =
      M (m+2) (n+1) a b + M m (n+2) a b + M (m+1) n a b := by
  rw [ht,add_mul,add_mul]
  simp only [M,← ph_add]
  rw [add_right_comm]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) <;> apply congrArg ph <;> push_cast <;> linarith
  · apply congrArg ph; push_cast; ring

theorem shift (q : Plane) (m n : ℕ) :
    tr q * F (m+1) (n+1) q =
      F (m+2) (n+1) q + F m (n+2) q + F (m+1) n q := by
  have aux (a b c : ℝ) (hs : a+b+c = 0) (ht : tr q = ph a + ph b + ph c) :
      tr q * D (m+1) (n+1) a b =
        D (m+2) (n+1) a b + D m (n+2) a b + D (m+1) n a b := by
    simp only [D]
    rw [mul_left_comm,mul_sub,step q m n a b c hs ht,
      step q m n b a c (by linarith) (by rw [ht,add_comm (ph b)])]
    ring
  have h := sum_zero q
  simp only [F,mul_add]
  rw [aux (A q) (C q) (B q) (by linarith) (by unfold tr; ring),
      aux (B q) (A q) (C q) (by linarith) (by unfold tr; ring),
      aux (C q) (B q) (A q) (by linarith) (by unfold tr; ring)]
  ring

theorem shift' (q : Plane) (m n : ℕ) :
    conj (tr q) * F (m+1) (n+1) q =
      F (m+1) (n+2) q + F (m+2) n q + F m (n+1) q := by
  simpa only [map_mul,map_add,conj_F] using congrArg (conj : ℂ → ℂ) (shift q n m)

end TriangleSimplicity.Equi
