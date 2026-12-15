import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Variational pressure for the Curie–Weiss model at unit coupling and
zero field. The additive constant log 2 is subtracted throughout. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace ShapeAnalysis.Schrodinger.CurieWeiss

def Φ (β x : ℝ) := log (cosh (β*x)) - β*x^2/2
def pressure (β : ℝ) := sSup (Φ β '' Icc (-1) 1)

theorem continuous_Φ (β : ℝ) : Continuous (Φ β) :=
  ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
    (fun x => (Real.cosh_pos _).ne')).sub (by fun_prop)

theorem maximum (β : ℝ) :
    ∃ x ∈ Icc (-1:ℝ) 1, Φ β x = pressure β ∧ ∀ y ∈ Icc (-1:ℝ) 1, Φ β y ≤ pressure β := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    (continuous_Φ β).continuousOn
  have he : IsGreatest (Φ β '' Icc (-1) 1) (Φ β x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact h hy
  exact ⟨x,hx,he.csSup_eq.symm, fun _ hy => (h hy).trans_eq he.csSup_eq.symm⟩

theorem high_temperature {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) : pressure β = 0 := by
  obtain ⟨x,_,hx,hm⟩ := maximum β
  have h := (log_le_iff_le_exp (cosh_pos _)).mpr (cosh_le_exp_half_sq (β*x))
  have hs := mul_nonneg (mul_nonneg hβ.1 (sub_nonneg.mpr hβ.2)) (sq_nonneg x)
  have ht := hm 0 (by norm_num)
  simp [Φ] at ht
  unfold Φ at hx
  linarith

theorem low_temperature {β : ℝ} (hβ : 1 < β) : 0 < pressure β := by
  let g := fun t : ℝ => β * (sinh (β*t) / cosh (β*t)) - β*t
  have hd (t : ℝ) : HasDerivAt (Φ β) (g t) t := by
    have hl := (hasDerivAt_id' t).const_mul β
    have hc := ((Real.hasDerivAt_cosh (β*t)).comp t hl).log (cosh_pos _).ne'
    have hs := hc.sub ((((hasDerivAt_id' t).pow 2).const_mul β).div_const 2)
    convert! hs using 1
    unfold g
    simp
    ring
  have hd0 : HasDerivAt g (β^2 - β) 0 := by
    have hl := (hasDerivAt_id' (0:ℝ)).const_mul β
    have hs := (Real.hasDerivAt_sinh (β*0)).comp 0 hl
    have hc := (Real.hasDerivAt_cosh (β*0)).comp 0 hl
    convert! (((hs.div hc (cosh_pos _).ne').const_mul β).sub hl) using 1
    simp [sq]
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t := by
    filter_upwards [hd0.tendsto_slope_zero_right.eventually
      (lt_mem_nhds (show 0 < β^2-β by nlinarith)),self_mem_nhdsWithin] with t ht ht'
    have hh : 0 < t := ht'
    have hg : g 0 = 0 := by simp [g]
    change 0 < t⁻¹ • (g (0+t) - g 0) at ht
    rw [hg,zero_add,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr hh.le)
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  let u := min r 1
  have hu : 0 < u := lt_min hr zero_lt_one
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (Φ β) g hu
    (continuous_Φ β).continuousOn (fun t _ => hd t)
  have hpos : 0 < g c := hs ⟨hc.1,hc.2.trans_le (min_le_left _ _)⟩
  rw [he,sub_zero,show Φ β 0 = 0 by simp [Φ],sub_zero] at hpos
  obtain ⟨_,_,_,hm⟩ := maximum β
  exact ((div_pos_iff_of_pos_right hu).mp hpos).trans_le
    (hm u ⟨by linarith,min_le_right _ _⟩)

theorem phase_transition : ¬ AnalyticAt ℝ pressure 1 := by
  intro h
  rcases h.eventually_eq_zero_or_eventually_ne_zero with hl|hr
  · obtain ⟨β,hβ,he⟩ := ((show ∀ᶠ β : ℝ in 𝓝[>] 1, 1 < β from self_mem_nhdsWithin).and
      (hl.filter_mono nhdsWithin_le_nhds)).exists
    exact (low_temperature hβ).ne' he
  · obtain ⟨β,hβ,hp,he⟩ := ((show ∀ᶠ β : ℝ in 𝓝[<] 1, β < 1 from self_mem_nhdsWithin).and
      (((lt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ x in 𝓝 (1:ℝ), 0 < x).filter_mono
        nhdsWithin_le_nhds).and (hr.filter_mono (nhdsLT_le_nhdsNE _)))).exists
    exact he (high_temperature ⟨hp.le,hβ.le⟩)

end ShapeAnalysis.Schrodinger.CurieWeiss
