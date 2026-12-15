import ShapeAnalysis.Schrodinger.WaterForceComparison
import ShapeAnalysis.Schrodinger.WaterForceOptimization
import ShapeAnalysis.Schrodinger.Quadratic

/-! A two-by-two interval test for the force error on the full trial
domain. The scalar inputs include the residual in the dual form norm
and a lower bound on the mass-orthogonal complement. -/

noncomputable section
open Matrix Intval2Lean Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water.Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : Space} {P : Realization x E} {K b σ g L M κ η γ p : ℝ}

/-- The quadratic form compares the signed field, augmented by p times
the excess energy, with γ times the squared mass norm. -/
structure ForceMatrix (g L M κ η γ p : ℝ) where
  boxes : Boxes 2 2
  factor : Rats 2 2
  pivots : Fin 2 → ℚ
  check : Quad.LDLCheck boxes factor pivots
  encl : Encloses boxes !![g-γ,-(L+p*η);-(L+p*η),p*κ-M-γ]
  pos : 0 < γ
  penalty : 0 ≤ p

theorem ForceMatrix.bound (C : ForceMatrix g L M κ η γ p) (t r : ℝ) :
    γ*(t^2+r^2) ≤ g*t^2 - 2*L*|t| *r - M*r^2 + p*(κ*r^2 - 2*|t| *η*r) := by
  let A : Reals 2 2 := !![g-γ,-(L+p*η);-(L+p*η),p*κ-M-γ]
  have hh : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have h := (Quad.ldl_psd _ _ C.check C.encl hh).dotProduct_mulVec_nonneg ![|t|,r]
  simp only [dotProduct,mulVec,star_trivial,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.of_apply,Matrix.cons_val_fin_one] at h
  linarith only [h,congrArg (fun a => (g-γ)*a) (sq_abs t)]

theorem unit_difference (P : Realization x E) (u v : State) :
    let t := P.m (P.embed v) (P.embed u)
    let y := P.embed u - t • P.embed v
    0 ≤ 1-t^2 ∧ 1-t^2 ≤ ‖y‖^2 := by
  let t := P.m (P.embed v) (P.embed u)
  let y := P.embed u - t • P.embed v
  have he : P.m y y = 1-t^2 := by
    simp [y,map_sub,map_smul,P.unit,P.m_symm (P.embed u) (P.embed v),t]
    ring
  have h : 0 ≤ P.m y y := by
    by_cases hy : y = 0
    · simp [hy]
    exact (P.mpos y hy).le
  exact ⟨he ▸ h,he ▸ P.mle y⟩

theorem KineticBound.signed (hk : P.KineticBound K)
    {r : ℝ} (hr : stretchOH x r ∈ shapes)
    (hm : ∀ᶠ s in 𝓝 r, P.Carries (stretchOH x s)) (u v : State)
    (hs : |σ| ≤ 1) (hg : g ≤ σ*(response (stretchOH x r) v.val-b))
    (hl : r^2*K*‖P.embed v‖ ≤ L) (hb : r^2*K + |8+b| ≤ M) :
    let t := P.m (P.embed v) (P.embed u)
    let y := P.embed u - t • P.embed v
    g*t^2 - 2*L*|t| *‖y‖ - M*‖y‖^2 ≤ σ*(response (stretchOH x r) u.val-b) := by
  let t := P.m (P.embed v) (P.embed u)
  let y := P.embed u - t • P.embed v
  let a := response (stretchOH x r) u.val
  let c := response (stretchOH x r) v.val
  have he : ‖P.embed u + t • P.embed v‖ ≤ ‖y‖ + 2*|t| *‖P.embed v‖ := by
    have hh := norm_add_le y ((2*t) • P.embed v)
    rw [show y + (2*t) • P.embed v = P.embed u + t • P.embed v by unfold y; module,
      norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    exact hh
  have hh : |a+8-t^2*(c+8)| ≤ r^2 * (K * ‖y‖ * (‖y‖ + 2*|t| *‖P.embed v‖)) :=
    (hk.response_bound hr hm u v t).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (mul_nonneg hk.1 (norm_nonneg _))) (sq_nonneg _))
  have h := P.unit_difference u v
  have hp : -(σ * (a+8-t^2*(c+8))) ≤ r^2 * (K * ‖y‖ * (‖y‖ + 2*|t| *‖P.embed v‖)) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hh
  have hq : σ*(8+b)*(1-t^2) ≤ |8+b| *‖y‖^2 := by
    have hh : σ*(8+b) ≤ |8+b| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs
    exact mul_le_mul hh h.2 h.1 (abs_nonneg _)
  change g*t^2 - 2*L*|t| *‖y‖ - M*‖y‖^2 ≤ σ*(a-b)
  change g ≤ σ*(c-b) at hg
  linarith only [hp,hq,mul_le_mul_of_nonneg_left hg (sq_nonneg t),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_right hl (mul_nonneg (abs_nonneg t) (norm_nonneg y))]

/-- A residual and a complement estimate for one trial at x suffice for
a signed bound on all low-energy states. The force need be evaluated
only at x and only on that one trial. -/
theorem certify_force (hx : x ∈ shapes) (hk : P.KineticBound K)
    (hm : ∀ᶠ r in 𝓝 (x 1), P.Carries (stretchOH x r))
    (v : State) {n : ℕ} (C : P.Complement (P.embed v) (energy (system x) v.val) κ n)
    (hr : ‖P.residual (P.embed v) (energy (system x) v.val)‖ ≤ η)
    (hs : |σ| ≤ 1) (hg : g < σ*(response x v.val-b))
    (hl : (x 1)^2*K*‖P.embed v‖ < L) (hb : (x 1)^2*K + |8+b| < M)
    (D : ForceMatrix g L M κ η γ p) : ForceSide x b σ := by
  have hγ := D.pos
  have hp := D.penalty
  let ε := γ/(2*(p+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,γ/2,half_pos hγ,?_⟩
  have hv : ∀ᶠ r in 𝓝 (x 1), g < σ*(response (stretchOH x r) v.val-b) := by
    have ht := (continuous_const (y := σ) |>.mul
      ((response_continuous x v.property).sub (continuous_const (y := b)))).continuousAt (x := x 1)
    exact ht (lt_mem_nhds (by simpa [stretch_self] using hg))
  have hw : ∀ᶠ r in 𝓝 (x 1), r^2*K*‖P.embed v‖ < L ∧ r^2*K + |8+b| < M := by
    apply Eventually.and
    · exact (show Continuous (fun r : ℝ => r^2*K*‖P.embed v‖) by fun_prop).continuousAt
        (gt_mem_nhds hl)
    exact (show Continuous (fun r : ℝ => r^2*K + |8+b|) by fun_prop).continuousAt
      (gt_mem_nhds hb)
  filter_upwards [hv,hw,stretch_near hx,eventually_eventually_nhds.mpr hm] with r hgr hw' hy hmr
  intro w hw hen
  let u : State := ⟨w,hw⟩
  let t := P.m (P.embed v) (P.embed u)
  let y := P.embed u - t • P.embed v
  have h₁ := hk.signed hy hmr u v hs hgr.le hw'.1.le hw'.2.le
  have h₂ := (P.split_lower (P.unit v) (P.energy_eq v) C hr (P.embed u)).1
  rw [P.energy_eq,P.unit,mul_one] at h₂
  have h₃ := D.bound t ‖y‖
  have h₄ : 1 ≤ t^2+‖y‖^2 := sub_le_iff_le_add'.mp (P.unit_difference u v).2
  have h₅ : energy (system x) u.val - energy (system x) v.val ≤ ε := by
    change energy (system x) w - _ ≤ ε
    linarith only [hen,BO.upper _ (value_spec hx) v.property]
  have h₆ : p*ε ≤ γ/2 := by
    have hh : ε*(2*(p+1)) = γ := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,he]
  change γ/2 ≤ σ*(response (stretchOH x r) u.val - b)
  change g*t^2 - 2*L*|t| *‖y‖ - M*‖y‖^2 ≤ _ at h₁
  change κ*‖y‖^2 - 2*|t| *η*‖y‖ ≤ _ at h₂
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (h₂.trans h₅) hp,
    mul_le_mul_of_nonneg_left h₄ hγ.le,h₆]

end ShapeAnalysis.Schrodinger.Water.Realization
