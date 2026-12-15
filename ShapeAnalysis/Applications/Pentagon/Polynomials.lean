import ShapeAnalysis.Applications.Pentagon.Moments
import ShapeAnalysis.Certificates.FluxInertia

/-! Integer polynomials in the oblique coordinates of the pentagon. -/
open SpectralGeometry ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open ShapeAnalysis.FEM.Reference.Poly
open scoped ContDiff
namespace ShapeAnalysis.Pentagon

noncomputable def arg (z : Plane) := point (X z - 1) (Y z - 1)
noncomputable def val (p : Terms) (z : Plane) := eval p (arg z)
noncomputable def mono (m : Term) (z : Plane) := (m.c : ℝ) * (X z ^ m.i * Y z ^ m.j)
theorem ms (m : Term) : ContDiff ℝ ∞ (mono m) := by unfold mono X Y; fun_prop
theorem nil : val [] = 0 := rfl
theorem cons (m : Term) (p : Terms) : val (m :: p) = mono m + val p := by
  ext z
  simp [val,eval,Term.value,side,arg,mono]
theorem vs (p : Terms) : ContDiff ℝ ∞ (val p) := by
  induction p with
  | nil => exact contDiff_const
  | cons m p ih => rw [cons]; exact (ms m).add ih
theorem vr (p : Terms) : val (reduce p) = val p := by unfold val; rw [eval_reduce]
theorem va (p q : Terms) : val (p ++ q) = val p + val q := by
  ext z
  simp [val,eval_append]
theorem vshift (u v : ℕ) (c : ℤ) (p : Terms) (z : Plane) :
    val (shift u v c p) z = c * X z ^ u * Y z ^ v * val p z := by
  simp [val,eval_shift,side,arg]

def expand (p : Terms) : Terms :=
  shift 1 1 36 p ++ shift 2 1 (-21) p ++ shift 1 2 (-21) p ++ shift 2 2 10 p ++
  shift 3 1 3 p ++ shift 1 3 3 p ++ shift 3 2 (-1) p ++ shift 2 3 (-1) p

theorem ve (p : Terms) : val (expand p) = bubble.p * val p := by
  ext z
  simp only [expand,va,Pi.add_apply,vshift,Pi.mul_apply,bubble]
  push_cast
  ring

def diff (i : Fin 2) (p : Terms) : Terms :=
  if i = 0 then shift 0 0 4 (Poly.deriv 0 p)
  else shift 0 0 4 (Poly.deriv 1 p) ++ shift 0 0 (-1) (Poly.deriv 0 p)

private theorem md (m : Term) (i : Fin 2) (z : Plane) :
    (if i = 0 then 4 * mono (m.partialAt 0) z else
      4 * mono (m.partialAt 1) z - mono (m.partialAt 0) z) = 4 * dd i (mono m) z := by
  let π (j : Fin 2) := (EuclideanSpace.proj j : Plane →L[ℝ] ℝ)
  have hx : HasFDerivAt X (π 0 - (4:ℝ)⁻¹ • π 1) z := by
    rw [show X = fun z => (π 0) z - (4:ℝ)⁻¹ * (π 1) z by ext; exact congrArg (_ - ·) (div_eq_inv_mul _ _)]
    exact (π 0).hasFDerivAt.sub ((π 1).hasFDerivAt.const_mul _)
  have hy : HasFDerivAt Y (π 1) z := (π 1).hasFDerivAt
  have hd := (((hx.pow m.i).mul (hy.pow m.j)).const_mul (m.c : ℝ))
  unfold dd
  rw [show fderiv ℝ (mono m) z = _ from hd.fderiv]
  fin_cases i <;> simp [Term.partialAt,mono,π,axis] <;> ring

theorem vd (i : Fin 2) (p : Terms) : val (diff i p) = (4 : ℝ) • dd i (val p) := by
  induction p with
  | nil => ext z; fin_cases i <;> simp [diff,Poly.deriv,shift,nil,dd]
  | cons m p ih =>
    rw [cons,dd_add (ms m) (vs p),smul_add,← ih]
    ext z
    have h := md m i z
    fin_cases i <;> norm_num [diff,va,vshift,
      show ∀ k, Poly.deriv k (m :: p) = m.partialAt k :: Poly.deriv k p from fun _ => rfl,
      cons] at h ⊢ <;> linarith

structure Trial where
  q : Terms
  f : Terms
  g : Terms
  h : Terms
  k : Terms

namespace Trial
variable (t : Trial)
def check (p q : Terms) := reduce (p ++ shift 0 0 (-1) q) = []
def load (p : Terms) := diff 0 (diff 0 p) ++ diff 1 (diff 1 p)
def balance := diff 0 t.h ++ diff 1 t.k ++ shift 0 0 4 t.f
structure Valid : Prop where
  boundary : check (expand t.q) t.f
  poisson : reduce (load t.f ++ t.g) = []
  divergence : reduce t.balance = []

theorem trace (ht : t.Valid) : val t.f = bubble.p * val t.q := by
  have h := congrArg val ht.boundary
  rw [vr,va,ve,nil] at h
  ext z
  have a := congrFun h z
  simp [vshift] at a ⊢
  linarith

theorem laplacian (ht : t.Valid) (z : Plane) : val t.g z = -16 * lap (val t.f) z := by
  have h := congrArg val ht.poisson
  rw [vr,va,load,va,vd,vd,vd,vd,dd_smul (smooth_dd (vs t.f) _),dd_smul (smooth_dd (vs t.f) _),nil] at h
  have a := congrFun h z
  simp [lap] at a ⊢
  linarith

theorem div (ht : t.Valid) (z : Plane) : dd 0 (val t.h) z + dd 1 (val t.k) z = -val t.f z := by
  have h := congrArg val ht.divergence
  rw [vr,balance,va,va,vd,vd,nil] at h
  have a := congrFun h z
  simp [vshift] at a ⊢
  linarith

end Trial
end ShapeAnalysis.Pentagon
