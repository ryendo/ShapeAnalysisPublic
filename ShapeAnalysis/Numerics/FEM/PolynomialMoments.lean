import ShapeAnalysis.Numerics.FEM.Polynomial

/-! Factorial-scaled mass integrals. Only integer arithmetic is needed for the double sum. -/
open MeasureTheory SpectralGeometry
namespace ShapeAnalysis.FEM.Reference.Poly

def fits (d : ℕ) (p : Terms) := p.all fun m => decide (m.i + m.j ≤ d)

def scale (d : ℕ) := (2*d+2).factorial

def weight (d i j : ℕ) : ℕ :=
  3^(i+j+2) * i.factorial * j.factorial * (scale d / (i+j+2).factorial)

def pair (d : ℕ) (m n : Term) : ℤ :=
  m.c * n.c * (weight d (m.i+n.i) (m.j+n.j) : ℤ)

def row (d : ℕ) (m : Term) : Terms → ℤ
  | [] => 0
  | n :: p => pair d m n + row d m p

def gram (d : ℕ) (p q : Terms) : ℤ :=
  p.foldr (fun m r => row d m q + r) 0

variable {d : ℕ} {m n : Term} {p q : Terms}

private theorem weight_eq {i j : ℕ} (h : i+j ≤ 2*d) :
    (weight d i j : ℝ) = (scale d : ℝ) *
      ∫ x, side 0 x ^ i * side 1 x ^ j ∂domain.measure := by
  rw [moment,weight,Nat.cast_mul,Nat.cast_div
    (show (i+j+2).factorial ∣ scale d from Nat.factorial_dvd_factorial (by omega))
    (by positivity)]
  push_cast
  ring

theorem pair_eq (hm : m.i + m.j ≤ d) (hn : n.i + n.j ≤ d) :
    (pair d m n : ℝ) = (scale d : ℝ) *
      ∫ x, m.value x * n.value x ∂domain.measure := by
  have he (x) : m.value x * n.value x =
      ((m.c : ℝ)*n.c) * (side 0 x ^ (m.i+n.i) * side 1 x ^ (m.j+n.j)) := by
    simp only [Term.value,pow_add]
    ring
  simp only [pair,Int.cast_mul,Int.cast_natCast,he,integral_const_mul]
  rw [weight_eq (by omega)]
  ring

private theorem fits_cons : fits d (m :: p) = true ↔ m.i + m.j ≤ d ∧ fits d p = true := by
  simp [fits]

theorem row_eq (hm : m.i + m.j ≤ d) (hq : fits d q) :
    (row d m q : ℝ) = (scale d : ℝ) *
      ∫ x, m.value x * eval q x ∂domain.measure := by
  induction q with
  | nil => simp [row,eval]
  | cons n q ih =>
    obtain ⟨hn,hq⟩ := fits_cons.mp hq
    simp only [row,Int.cast_add,pair_eq hm hn,ih hq,eval,Pi.add_apply,mul_add]
    rw [← mul_add]
    congr 1
    exact (integral_add (int_cont domain (m.smooth.continuous.mul n.smooth.continuous))
      (int_cont domain (m.smooth.continuous.mul (smooth q).continuous))).symm

theorem gram_eq (hp : fits d p) (hq : fits d q) :
    (gram d p q : ℝ) = (scale d : ℝ) *
      ∫ x, eval p x * eval q x ∂domain.measure := by
  induction p with
  | nil => simp [gram,eval]
  | cons m p ih =>
    obtain ⟨hm,hp⟩ := fits_cons.mp hp
    rw [show gram d (m :: p) q = row d m q + gram d p q from rfl]
    simp only [Int.cast_add,row_eq hm hq,ih hp,eval,Pi.add_apply,add_mul]
    rw [← mul_add]
    congr 1
    exact (integral_add (int_cont domain (m.smooth.continuous.mul (smooth q).continuous))
      (int_cont domain ((smooth p).continuous.mul (smooth q).continuous))).symm

end ShapeAnalysis.FEM.Reference.Poly
