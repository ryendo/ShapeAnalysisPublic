import ShapeAnalysis.Applications.Pentagon.Polynomials

/-! Checked integer quadrature for exact polynomial integrals. -/
open MeasureTheory SpectralGeometry ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference.Poly
namespace ShapeAnalysis.Pentagon

structure Rule where
  factor : ℕ
  weights : Array (Array ℤ)

def Rule.w (R : Rule) (i j : ℕ) := ((R.weights[i]?).getD #[])[j]?.getD 0

def Rule.test (R : Rule) (d i : ℕ) : Bool :=
  (List.range (2*d+1-i)).all fun j => decide ((R.w i j : ℚ) = R.factor * moment i j)

structure Rule.Valid (R : Rule) (d : ℕ) : Prop where
  pos : 0 < R.factor
  tests : (List.range (2*d+1)).all (R.test d)

theorem Rule.Valid.weight_eq {R : Rule} {d i j : ℕ} (h : R.Valid d) (hij : i+j ≤ 2*d) :
    (R.w i j : ℝ) = (R.factor : ℝ) * (moment i j : ℝ) := by
  have hi := List.all_eq_true.mp h.tests i (List.mem_range.mpr (by omega))
  have hj := of_decide_eq_true (List.all_eq_true.mp hi j (List.mem_range.mpr (by omega)))
  exact_mod_cast hj

def product (R : Rule) (m n : Term) : ℤ :=
  m.c * n.c * (R.w (m.i+n.i) (m.j+n.j) : ℤ)

def line (R : Rule) (m : Term) : Terms → ℤ
  | [] => 0
  | n :: p => product R m n + line R m p

def sumPair (R : Rule) (p q : Terms) : ℤ :=
  p.foldr (fun m r => line R m q + r) 0

variable {R : Rule} {d : ℕ} (ok : R.Valid d) {m n : Term} {p q : Terms}

include ok in
theorem pair_eq (hm : m.i + m.j ≤ d) (hn : n.i + n.j ≤ d) :
    (product R m n : ℝ) = (R.factor : ℝ) *
      ∫ x, mono m x * mono n x ∂Ω.measure := by
  have he (x) : mono m x * mono n x =
      ((m.c : ℝ)*n.c) * (X x ^ (m.i+n.i) * Y x ^ (m.j+n.j)) := by
    simp only [mono,pow_add]
    ring
  simp only [product,Int.cast_mul,he,integral_const_mul]
  rw [moment_eq,ok.weight_eq (by omega)]
  ring

private theorem fits_cons : fits d (m :: p) = true ↔ m.i + m.j ≤ d ∧ fits d p = true := by
  simp [fits]

include ok in
theorem row_eq (hm : m.i + m.j ≤ d) (hq : fits d q) :
    (line R m q : ℝ) = (R.factor : ℝ) *
      ∫ x, mono m x * val q x ∂Ω.measure := by
  induction q with
  | nil => simp [line,nil]
  | cons n q ih =>
    obtain ⟨hn,hq⟩ := fits_cons.mp hq
    simp only [line,Int.cast_add,pair_eq ok hm hn,ih hq,cons,Pi.add_apply,mul_add]
    rw [← mul_add]
    congr 1
    exact (integral_add (int_cont Ω ((ms m).continuous.mul (ms n).continuous))
      (int_cont Ω ((ms m).continuous.mul (vs q).continuous))).symm

include ok in
theorem gram_eq (hp : fits d p) (hq : fits d q) :
    (sumPair R p q : ℝ) = (R.factor : ℝ) *
      ∫ x, val p x * val q x ∂Ω.measure := by
  induction p with
  | nil => simp [sumPair,nil]
  | cons m p ih =>
    obtain ⟨hm,hp⟩ := fits_cons.mp hp
    rw [show sumPair R (m :: p) q = line R m q + sumPair R p q from rfl]
    simp only [Int.cast_add,row_eq ok hm hq,ih hp,cons,Pi.add_apply,add_mul]
    rw [← mul_add]
    congr 1
    exact (integral_add (int_cont Ω ((ms m).continuous.mul (vs q).continuous))
      (int_cont Ω ((vs p).continuous.mul (vs q).continuous))).symm

theorem splitPair (R : Rule) (k : ℕ) (p q : Terms) :
    sumPair R p q = sumPair R (p.take k) q + sumPair R (p.drop k) q := by
  induction p generalizing k with
  | nil => simp [sumPair]
  | cons m p ih =>
    cases k with
    | zero => simp [sumPair]
    | succ k =>
      have h := ih k
      simp only [sumPair,List.foldr_cons,List.take_succ_cons,List.drop_succ_cons] at h ⊢
      rw [h,add_assoc]

end ShapeAnalysis.Pentagon
