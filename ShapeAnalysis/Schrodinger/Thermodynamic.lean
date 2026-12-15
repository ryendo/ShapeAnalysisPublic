import ShapeAnalysis.Schrodinger.Phase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite spin sums with errors in the exponent per site. The saddle point
bound loses a factor of at most n+1, the number of possible magnetizations. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace ShapeAnalysis.Schrodinger.CurieWeiss
variable {n : ℕ} {β δ : ℝ}
abbrev Spins (n : ℕ) := Fin n → Bool

def up (σ : Spins n) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => σ i).card,Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans_eq (by simp))⟩

def magnetization (k : Fin (n+1)) : ℝ := (2*(k.val:ℝ)-n) / n
def spin (b : Bool) : ℝ := (if b then 2 else 0) - 1

theorem magnetization_bound (hn : 0 < n) (k : Fin (n+1)) :
    magnetization k ∈ Icc (-1:ℝ) 1 := by
  have hk : (k.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hp : 0 < (n:ℝ) := by positivity
  unfold magnetization
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]

theorem spin_sum (hn : 0 < n) (σ : Spins n) :
    ∑ i, spin (σ i) = (n:ℝ) * magnetization (up σ) := by
  simp only [spin,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,magnetization,up]
  have : 0 < (n:ℝ) := by positivity
  field_simp

def weight (β : ℝ) (e : Spins n → ℝ) (σ : Spins n) :=
  exp (n * (β * magnetization (up σ)^2 / 2 + e σ))

def Z (β : ℝ) (e : Spins n → ℝ) := ∑ σ, weight β e σ

def field (β x d : ℝ) (σ : Spins n) :=
  exp (n * (β * x * magnetization (up σ) - β*x^2/2 + d))

theorem factorize (hn : 0 < n) (β x d : ℝ) :
    (∑ σ : Spins n, field β x d σ) = exp (n * (log 2 + Φ β x + d)) := by
  let w := fun b => exp (β*x*spin b - β*x^2/2 + d)
  have h (σ : Spins n) : field β x d σ = ∏ i, w (σ i) := by
    unfold field w
    rw [← Real.exp_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      spin_sum hn,Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul]
    congr 1
    ring
  have hw : (∑ b, w b) = exp (log 2 + Φ β x + d) := by
    rw [Fintype.sum_bool,Φ,exp_add,exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2),
      exp_log (cosh_pos _),Real.cosh_eq]
    unfold w
    simp only [spin,if_true,Bool.false_eq_true,if_false,zero_sub,
      show (2:ℝ)-1 = 1 by norm_num,mul_one,mul_neg,exp_add,exp_sub]
    ring
  simp_rw [h]
  rw [← Fintype.sum_pow w,hw,Real.exp_nat_mul]

theorem sandwich (hn : 0 < n) (hb : 0 ≤ β) (e : Spins n → ℝ) (he : ∀ σ, |e σ| ≤ δ) :
    exp (n * (log 2 + pressure β - δ)) ≤ Z β e ∧
    Z β e ≤ (n+1:ℝ) * exp (n * (log 2 + pressure β + δ)) := by
  obtain ⟨x,_,hx,hm⟩ := maximum β
  constructor
  · rw [sub_eq_add_neg,← hx,← factorize hn]
    apply Finset.sum_le_sum
    intro σ _
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    linarith only [(abs_le.mp (he σ)).1,mul_nonneg hb (sq_nonneg (magnetization (up σ)-x))]
  calc
    _ ≤ ∑ σ : Spins n, ∑ k : Fin (n+1), field β (magnetization k) δ σ := by
      apply Finset.sum_le_sum
      intro σ _
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => field β (magnetization k) δ σ)
        (fun _ _ => (exp_pos _).le) (Finset.mem_univ (up σ)))
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      linarith only [(abs_le.mp (he σ)).2]
    _ = ∑ k : Fin (n+1), exp (n * (log 2 + Φ β (magnetization k) + δ)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => factorize hn _ _ _
    _ ≤ ∑ _k : Fin (n+1), exp (n * (log 2 + pressure β + δ)) := by
      apply Finset.sum_le_sum
      intro k _
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      linarith only [hm _ (magnetization_bound hn k)]
    _ = _ := by simp

def specific (β : ℝ) (e : Spins n → ℝ) := log (Z β e) / n - log 2

theorem finite_error (hn : 0 < n) (hb : 0 ≤ β) (e : Spins n → ℝ)
    (he : ∀ σ, |e σ| ≤ δ) :
    pressure β - δ ≤ specific β e ∧
      specific β e ≤ pressure β + δ + log (n+1) / n := by
  obtain ⟨hl,hu⟩ := sandwich hn hb e he
  have hz := (exp_pos _).trans_le hl
  have hp : 0 < (n:ℝ) := by positivity
  have h := log_le_log (exp_pos _) hl
  rw [log_exp] at h
  have h' := log_le_log hz hu
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at h'
  unfold specific
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]; linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    field_simp
    linarith

/-- A uniform o(1) perturbation of the exponent per spin preserves the
limiting pressure at every fixed nonnegative inverse temperature. -/
theorem thermodynamic_limit (hb : 0 ≤ β) (e : ∀ n, Spins n → ℝ)
    (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ σ, |e n σ| ≤ d n) :
    Tendsto (fun n => specific β (e n)) atTop (𝓝 (pressure β)) := by
  have hlog : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha
    have hs : Tendsto (fun n : ℕ => (1:ℝ) + 1 / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [← zero_mul (1:ℝ)]
    apply (ht.mul hs).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,id_eq]
    have : 0 < (n:ℝ) := by positivity
    field_simp
  have ht := he.and (eventually_gt_atTop 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n => pressure β - d n)
    (h := fun n => pressure β + d n + log ((n:ℝ)+1) / n)
  · simpa using (tendsto_const_nhds (x := pressure β)).sub hd
  · simpa using ((tendsto_const_nhds (x := pressure β)).add hd).add hlog
  · exact ht.mono fun n hn => (finite_error hn.2 hb (e n) hn.1).1
  · exact ht.mono fun n hn => (finite_error hn.2 hb (e n) hn.1).2

theorem exact_limit (hb : 0 ≤ β) :
    Tendsto (fun n => specific β (fun _ : Spins n => 0)) atTop (𝓝 (pressure β)) :=
  thermodynamic_limit hb (fun _ _ => 0) (fun _ => 0) tendsto_const_nhds (by simp)

/-- The nonanalyticity survives any perturbation satisfying the stated
uniform per-site error bound. No uniformity in temperature is required. -/
theorem robust_transition (P : ℝ → ℝ) (e : ℝ → ∀ n, Spins n → ℝ)
    (d : ℝ → ℕ → ℝ) (hd : ∀ β > 0, Tendsto (d β) atTop (𝓝 0))
    (he : ∀ β > 0, ∀ᶠ n in atTop, ∀ σ, |e β n σ| ≤ d β n)
    (hp : ∀ β > 0, Tendsto (fun n => specific β (e β n)) atTop (𝓝 (P β))) :
    ¬ AnalyticAt ℝ P 1 := by
  intro h
  apply phase_transition
  apply h.congr
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with β hb
  exact tendsto_nhds_unique (hp β hb) (thermodynamic_limit (le_of_lt hb) _ _ (hd β hb) (he β hb))

end ShapeAnalysis.Schrodinger.CurieWeiss
