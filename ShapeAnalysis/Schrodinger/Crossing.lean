import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic.LinearCombination

/-! A real symmetric two-state Hamiltonian. The real plane is represented by ℂ.
A continuous nonzero upper eigenvector cannot close up along the prescribed
loop. Applied to a continuous square root, this detects a degeneracy inside. -/
noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace ShapeAnalysis.Schrodinger.Crossing

def H (a : ℝ) (f v : ℂ) := (a:ℂ) * v + f * conj v

theorem coordinates (a : ℝ) (f v : ℂ) :
    (H a f v).re = (a + f.re)*v.re + f.im*v.im ∧
    (H a f v).im = f.im*v.re + (a - f.re)*v.im := by
  simp [H]; constructor <;> ring

def upper (a : ℝ) (f : ℂ) := a + ‖f‖
def lower (a : ℝ) (f : ℂ) := a - ‖f‖

theorem levels (a : ℝ) (f : ℂ) :
    (∃ v : ℂ, v ≠ 0 ∧ H a f v = (upper a f : ℂ) * v ∧
      H a f (I * v) = (lower a f : ℂ) * (I*v)) ∧
    (upper a f = lower a f ↔ f = 0) := by
  have he : ∃ v : ℂ, v ≠ 0 ∧ f * conj v = (‖f‖:ℂ)*v := by
    by_cases h : f = 0
    · exact ⟨1,one_ne_zero,by simp [h]⟩
    let v := Complex.exp (Complex.log f / 2)
    have hv : v ^ 2 = f := by
      unfold v
      rw [sq,← Complex.exp_add,add_halves,Complex.exp_log h]
    refine ⟨v,by intro e; apply h; rw [← hv,e]; norm_num,?_⟩
    rw [← hv,norm_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  obtain ⟨v,hv,e⟩ := he
  refine ⟨⟨v,hv,?_,?_⟩,?_⟩
  · simp only [H,upper,ofReal_add,e]; ring
  · simp only [H,lower,ofReal_sub,map_mul,conj_I]
    linear_combination -I * e
  · unfold upper lower
    rw [← norm_eq_zero (a := f)]
    constructor <;> intro hi <;> linarith

def half (t : ℝ) := Complex.exp (t * I)
def boundary (t : ℝ) := half t ^ 2

theorem unit (t : ℝ) : ‖half t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- The allowable perturbation is pointwise and need not be constant. -/
theorem sign_obstruction (f v : ℝ → ℂ)
    (near : ∀ t ∈ Icc 0 Real.pi, ‖f t - boundary t‖ < 1)
    (hv : ContinuousOn v (Icc 0 Real.pi))
    (ne : ∀ t ∈ Icc 0 Real.pi, v t ≠ 0)
    (eigen : ∀ t ∈ Icc 0 Real.pi, f t * conj (v t) = (‖f t‖:ℂ) * v t) :
    v Real.pi ≠ v 0 := by
  intro eq
  let g := fun t => (v t * conj (half t)).re
  have hc : ContinuousOn g (Icc 0 Real.pi) := by unfold g half; fun_prop
  have he : g Real.pi = -g 0 := by simp [g,half,eq]
  obtain ⟨t,ht,ht'⟩ : (0:ℝ) ∈ g '' Icc 0 Real.pi := by
    rcases le_total 0 (g 0) with h|h
    · exact intermediate_value_Icc' Real.pi_pos.le hc ⟨by linarith,h⟩
    · exact intermediate_value_Icc Real.pi_pos.le hc ⟨h,by linarith⟩
  have ha : v t * conj (half t) = -conj (v t * conj (half t)) := by
    change (v t * conj (half t)).re = 0 at ht'
    apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,ht',neg_zero,neg_neg]
  have hu : half t * conj (half t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit]; norm_num
  rw [map_mul,starRingEnd_self_apply] at ha
  have hb : v t = -boundary t * conj (v t) := by
    unfold boundary
    linear_combination half t * ha - v t * hu
  have hneg : f t = -(‖f t‖:ℂ)*boundary t := by
    apply mul_right_cancel₀ (show conj (v t) ≠ 0 by simp [ne t ht])
    rw [eigen t ht]
    linear_combination (‖f t‖:ℂ) * hb
  have hn := near t ht
  rw [show f t - boundary t = -((‖f t‖:ℂ) + 1)*boundary t by
        linear_combination hneg, norm_mul,norm_neg,← ofReal_one,← ofReal_add,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
        boundary,norm_pow,unit] at hn
  norm_num at hn
  exact (norm_nonneg _).not_gt hn

/-- Perturb the traceless coefficients on the circle by strictly less than
the unperturbed radius. Continuity on the closed disk suffices. -/
theorem detect {f : ℂ → ℂ} (a : ℂ → ℝ)
    (hc : ContinuousOn f (closedBall 0 1))
    (near : ∀ z : ℂ, ‖z‖ = 1 → ‖f z - z‖ < 1) :
    ∃ z ∈ ball (0:ℂ) 1, upper (a z) (f z) = lower (a z) (f z) := by
  have hu (t : ℝ) : ‖boundary t‖ = 1 := by simp [boundary,norm_pow,unit]
  by_contra! hn
  have ha (x : ℂ) (hx : x ∈ closedBall 0 1) : f x ≠ 0 := by
    rw [mem_closedBall,dist_zero_right] at hx
    rcases hx.eq_or_lt with he|he
    · intro h
      have := near x he
      simp [h,he] at this
    exact mt (levels (a x) (f x)).2.mpr (hn x (by simpa using he))
  let D := closedBall (0:ℂ) 1
  let g : D → ℂ := fun p => f p
  have hD : Convex ℝ D := convex_closedBall _ _
  let := hD.locallyPathConnectedSpace ℂ
  let := hD.contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩
  have hu' : IsSimplyConnected (univ : Set D) :=
    (Homeomorph.Set.univ D).toHomotopyEquiv.simplyConnectedSpace
  have hnz : 0 ∉ g '' univ := by
    rintro ⟨p,_,hp⟩
    exact ha _ p.property hp
  have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hc
  obtain ⟨w,cw,hw⟩ := Complex.exists_continuousOn_pow_eq hu' isOpen_univ
    cg.continuousOn hnz (by decide : 2 ≠ 0)
  let γ : ℝ → D := fun t => ⟨boundary t, by simp [D,hu]⟩
  have cγ : Continuous γ := by unfold γ boundary half; fun_prop
  apply sign_obstruction (g ∘ γ) (w ∘ γ) (fun t _ => near _ (hu t))
    (((continuousOn_univ.mp cw).comp cγ).continuousOn)
  · intro t _ ht
    apply ha _ (γ t).property
    change w (γ t) = 0 at ht
    change g (γ t) = 0
    rw [← hw,ht]; norm_num
  · intro t _
    simp only [Function.comp_apply,← hw,norm_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  · apply congrArg w
    apply Subtype.ext
    change boundary Real.pi = boundary 0
    simp [boundary,half]

/-- A quadratic approximation of the two traceless coefficients gives
the same order of accuracy for the cone, even at the vertex. -/
theorem cone_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p x : E} (a : ℝ) (f : E → ℂ) (L : E →L[ℝ] ℂ) {C : ℝ}
    (h : ‖f x - L (x-p)‖ ≤ C * ‖x-p‖^2) :
    |(upper a (f x) - lower a (f x)) - 2 * ‖L (x-p)‖| ≤ 2*C * ‖x-p‖^2 := by
  have he := (abs_norm_sub_norm_le _ _).trans h
  unfold upper lower
  rw [abs_le] at *
  constructor <;> linarith [he.1,he.2]

end ShapeAnalysis.Schrodinger.Crossing
