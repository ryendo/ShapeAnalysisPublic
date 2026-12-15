import ShapeAnalysis.Analysis.TriangleHessian
import ShapeAnalysis.Numerics.FEM.Quartic

/-! Exact differentiation of integer polynomials in the two translated leg coordinates. -/
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Poly

structure Term where
  i : ℕ
  j : ℕ
  c : ℤ
  deriving DecidableEq

abbrev Terms := List Term

noncomputable def Term.value (m : Term) (x : Plane) :=
  (m.c : ℝ) * (side 0 x ^ m.i * side 1 x ^ m.j)

noncomputable def eval : Terms → Plane → ℝ
  | [] => 0
  | m :: p => m.value + eval p

theorem Term.smooth (m : Term) : ContDiff ℝ ∞ m.value := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (side i) :=
    contDiff_const.add (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (((h 0).pow _).mul ((h 1).pow _))

theorem smooth (p : Terms) : ContDiff ℝ ∞ (eval p) := by
  induction p with
  | nil => exact contDiff_const
  | cons m p ih => exact m.smooth.add ih

def Term.partialAt (m : Term) (k : Fin 2) : Term :=
  if k = 0 then ⟨m.i-1, m.j, m.c*m.i⟩ else ⟨m.i, m.j-1, m.c*m.j⟩

theorem Term.derivative (m : Term) (k : Fin 2) : dd k m.value = (m.partialAt k).value := by
  ext x
  have hs (i : Fin 2) : HasFDerivAt (side i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.const_add 1
  have hd := (((hs 0).pow m.i).mul ((hs 1).pow m.j)).const_mul (m.c : ℝ)
  unfold dd
  rw [show fderiv ℝ m.value x = _ from hd.fderiv]
  fin_cases k <;> simp [partialAt, value, axis] <;> ring

def deriv (k : Fin 2) (p : Terms) : Terms := p.map (·.partialAt k)

theorem eval_deriv (k : Fin 2) (p : Terms) : eval (deriv k p) = dd k (eval p) := by
  induction p with
  | nil => ext x; simp [deriv,eval,dd]
  | cons m p ih =>
    rw [show deriv k (m :: p) = m.partialAt k :: deriv k p from rfl,eval,ih,eval,
      dd_add m.smooth (smooth p),m.derivative]

/-- Combine like powers before taking any pairwise moments. -/
def collect (m : Term) : Terms → Terms
  | [] => if m.c = 0 then [] else [m]
  | n :: p =>
    if m.i = n.i ∧ m.j = n.j then
      if m.c+n.c = 0 then p else ⟨m.i,m.j,m.c+n.c⟩ :: p
    else n :: collect m p

theorem eval_collect (m : Term) (p : Terms) : eval (collect m p) = m.value + eval p := by
  induction p with
  | nil => rw [collect]; split <;> ext x <;> simp_all [eval, Term.value]
  | cons n p ih =>
    rw [collect,eval]
    split
    · next h =>
      split <;> ext x <;> simp only [eval,Pi.add_apply,Term.value,h.1,h.2,Int.cast_add]
      · next he =>
        have hc : (m.c:ℝ)+n.c = 0 := by exact_mod_cast he
        rw [← add_assoc,← add_mul,hc,zero_mul,zero_add]
      · ring
    · rw [eval,ih,add_left_comm]

def reduce (p : Terms) := p.foldr collect []

theorem eval_reduce (p : Terms) : eval (reduce p) = eval p := by
  induction p with
  | nil => rfl
  | cons m p ih => rw [show reduce (m :: p) = collect m (reduce p) from rfl,eval_collect,ih,eval]

def shift (u v : ℕ) (c : ℤ) (p : Terms) : Terms :=
  p.map fun m => ⟨m.i+u,m.j+v,c*m.c⟩

theorem eval_shift (u v : ℕ) (c : ℤ) (p : Terms) (x : Plane) :
    eval (shift u v c p) x = c * side 0 x ^ u * side 1 x ^ v * eval p x := by
  induction p with
  | nil => simp [shift,eval]
  | cons m p ih =>
    rw [show shift u v c (m :: p) = ⟨m.i+u,m.j+v,c*m.c⟩ :: shift u v c p from rfl,
      eval,eval,Pi.add_apply,ih]
    simp only [Pi.add_apply,Term.value,pow_add,Int.cast_mul]
    ring

theorem eval_append (p q : Terms) : eval (p ++ q) = eval p + eval q := by
  induction p <;> simp_all [eval,add_assoc]

def trial (q : Terms) : Terms :=
  reduce (shift 1 1 3 q ++ shift 2 1 (-1) q ++ shift 1 2 (-1) q)

theorem eval_trial (q : Terms) : eval (trial q) = Quartic.bubble.p * eval q := by
  ext x
  simp only [trial,eval_reduce,eval_append,Pi.add_apply,eval_shift,Pi.mul_apply]
  change _ = side 0 x * side 1 x * (3 - side 0 x - side 1 x) * eval q x
  push_cast
  ring

end ShapeAnalysis.FEM.Reference.Poly
