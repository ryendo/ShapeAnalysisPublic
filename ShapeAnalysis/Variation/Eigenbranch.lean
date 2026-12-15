import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First variation on a common reference space. -/
noncomputable section
open Filter Topology

namespace ShapeAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

/-- A continuous choice of eigenvectors through the reference point suffices.
The moving energy and mass forms have derivatives in operator norm. -/
theorem eigenbranch_hasDerivAt {A M : ℝ → Form E} {A' M' : Form E}
    {u : ℝ → E} {μ : ℝ → ℝ} {x : ℝ}
    (ha : HasDerivAt A A' x) (hm : HasDerivAt M M' x) (hu : ContinuousAt u x)
    (unit : M x (u x) (u x) = 1)
    (left : ∀ v, A x v (u x) = μ x * M x v (u x))
    (right : ∀ᶠ t in 𝓝 x, ∀ v, A t (u t) v = μ t * M t (u t) v) :
    HasDerivAt μ (A' (u x) (u x) - μ x * M' (u x) (u x)) x := by
  let _ : ContinuousEval (Form E) E (E →L[ℝ] ℝ) := ⟨continuous_fst.clm_apply continuous_snd⟩
  let _ : ContinuousEval (E →L[ℝ] ℝ) E ℝ := ⟨continuous_fst.clm_apply continuous_snd⟩
  have hut := hu.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have hv := tendsto_const_nhds (x := u x) (f := 𝓝[≠] x)
  have hA := (((hasDerivAt_iff_tendsto_slope (f := A)).mp ha).eval hut).eval hv
  have hM := (((hasDerivAt_iff_tendsto_slope (f := M)).mp hm).eval hut).eval hv
  have hd := (((HasDerivAt.continuousAt (f := M) hm).tendsto.mono_left nhdsWithin_le_nhds).eval hut).eval hv
  rw [unit] at hd
  have ht := (hA.sub ((tendsto_const_nhds (x := μ x)).mul hM : Tendsto
    (fun t => μ x * slope M x t (u t) (u x)) _ _)).div hd one_ne_zero
  rw [div_one] at ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ht.congr' ?_
  filter_upwards [hd.eventually_ne one_ne_zero, right.filter_mono nhdsWithin_le_nhds] with t hn he
  simp only [Pi.div_apply, slope_def_field, slope_def_module, smul_apply,
    sub_apply, smul_eq_mul, he, left]
  apply (div_eq_iff hn).mpr
  rw [div_eq_mul_inv]
  ring

/-- Stability of the derivative form evaluated on an approximate vector. -/
theorem form_error (B : Form E) (u v : E) :
    |B u u - B v v| ≤ ‖B‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hid : B u u - B v v = B (u - v) u + B v (u - v) := by
    rw [map_sub, sub_apply, map_sub]
    ring
  rw [hid, ← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ((add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)).trans ?_)
  exact le_of_eq (by ring)

end ShapeAnalysis
