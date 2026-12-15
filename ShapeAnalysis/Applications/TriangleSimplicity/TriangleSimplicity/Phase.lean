import TriangleSimplicity.Chamber

/-! The trace of the three phases separates points even on the walls. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

def ph (t : ℝ) := Complex.exp (t*Complex.I)
theorem ph_smooth : ContDiff ℝ ∞ ph :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
theorem ph_re (t) : (ph t).re = cos t := Complex.exp_ofReal_mul_I_re _
theorem ph_im (t) : (ph t).im = sin t := Complex.exp_ofReal_mul_I_im _
theorem ph_zero : ph 0 = 1 := by simp [ph]
theorem ph_add (a b) : ph (a+b) = ph a * ph b := by
  simp [ph,add_mul,Complex.exp_add]
theorem ph_neg (a) : ph (-a) = conj (ph a) := by
  simp [ph,← Complex.exp_conj]
theorem ph_pair (a) : ph a + ph (-a) = ↑(2*cos a : ℝ) := by
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,ph_re,ph_im,cos_neg,sin_neg,Complex.ofReal_re,Complex.ofReal_im] <;> ring

def tr (q : Plane) := ph (A q) + ph (B q) + ph (C q)

theorem tr_smooth : ContDiff ℝ ∞ tr :=
  ((ph_smooth.comp A.contDiff).add (ph_smooth.comp B.contDiff)).add
    (ph_smooth.comp C.contDiff)

theorem sum_zero (x : Plane) : A x + B x + C x = 0 := by
  simp [A,B,C]; ring

theorem poly (x : Plane) (u : ℂ) :
    (u-ph (A x))*(u-ph (B x))*(u-ph (C x)) =
      u^3-tr x*u^2+conj (tr x)*u-1 := by
  have s := sum_zero x
  have e : ph (A x)*ph (B x)*ph (C x) = 1 := by rw [← ph_add,← ph_add,s,ph_zero]
  have f : conj (tr x) =
      ph (A x)*ph (B x)+ph (A x)*ph (C x)+ph (B x)*ph (C x) := by
    rw [tr,map_add,map_add,← ph_neg,← ph_neg,← ph_neg,← ph_add,← ph_add,← ph_add,
      show -A x = B x + C x by linarith,show -B x = A x + C x by linarith,
      show -C x = A x + B x by linarith]
    ring
  rw [f,tr]
  linear_combination -e

theorem root {x y : Plane} (e : tr x = tr y) :
    ph (C x) = ph (A y) ∨ ph (C x) = ph (B y) ∨ ph (C x) = ph (C y) := by
  have f := poly x (ph (C x))
  rw [e,← poly] at f
  simpa only [sub_self,mul_zero,eq_comm (a := (0:ℂ)),mul_eq_zero,sub_eq_zero,or_assoc] using f

theorem full_turn {a b : ℝ} (e : ph a = ph b) (h : a < b) : a + 2*π ≤ b := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e.symm
  have r := congrArg Complex.im hn
  simp at r
  have hn' : 1 ≤ n := by
    by_contra! c
    have nc : (n:ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    nlinarith [pi_pos]
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  nlinarith [pi_pos]

theorem order (x : X) : C x ≤ B x ∧ B x ≤ A x ∧ A x ≤ C x + 2*π := by
  obtain ⟨a,b,c⟩ := chamber x.property
  simp only [A,B,C,add_apply,sub_apply,
    smul_apply,smul_eq_mul]
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem least {x y : X} (e : tr x = tr y) : C x ≤ C y := by
  by_contra! h
  obtain ⟨a,b,c⟩ := order x
  obtain ⟨d,f,g⟩ := order y
  have w₁ : C y + 2*π ≤ A x := by
    rcases root e.symm with u|u|u
    · exact full_turn u (by linarith)
    · exact (full_turn u (by linarith)).trans b
    · exact (full_turn u h).trans (a.trans b)
  have w₂ : C x < B y := by linarith [sum_zero x,sum_zero y]
  rcases root e with u|u|u
  · linarith [full_turn u (w₂.trans_le f)]
  · linarith [full_turn u w₂]
  · linarith [full_turn u.symm h]

theorem separate {x y : X} (e : tr x = tr y) : x = y := by
  have ec := le_antisymm (least e) (least e.symm)
  have ez : z x = z y := by
    change -2*z x = -2*z y at ec
    linarith
  have eq (q : Plane) : tr q = ph (z q) * ↑(2*cos (w q) : ℝ) + ph (C q) := by
    rw [tr,← ph_pair,mul_add,← ph_add,← ph_add,← sub_eq_add_neg]
    rfl
  rw [eq,eq,ec,ez] at e
  have r : 2*cos (w x) = 2*cos (w y) :=
    Complex.ofReal_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) (add_right_cancel e))
  have mem (q : X) : w q ∈ Icc 0 π := by
    obtain ⟨a,b,c⟩ := chamber q.property
    exact ⟨a,by linarith⟩
  have ew : w x = w y := strictAntiOn_cos.injOn (mem x) (mem y) (by linarith)
  have hn : k ≠ 0 := by unfold k; positivity
  have hj : j ≠ 0 := by unfold j; have := hpos; positivity
  apply Subtype.ext
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hn ez
  · exact mul_left_cancel₀ hj ew

end TriangleSimplicity.Equi
