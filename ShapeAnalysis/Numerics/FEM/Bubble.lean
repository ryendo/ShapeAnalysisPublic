import ShapeAnalysis.Analysis.ConformingHat

/-! Conforming bubbles on a bounded open set, with an arbitrary smooth multiplier. -/
noncomputable section
open Set Filter Topology MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
variable {d : ℕ} {Ω : EuclideanDomain d}

structure Bubble (Ω : EuclideanDomain d) where
  p : Euc d → ℝ
  smooth : ContDiff ℝ ∞ p
  pos (x) : x ∈ (Ω.carrier : Set (Euc d)) → 0 < p x
  boundary (x) : x ∈ frontier (Ω.carrier : Set (Euc d)) → p x = 0

namespace Bubble
variable (b : Bubble Ω) {q : Euc d → ℝ}

def cut (q : Euc d → ℝ) (n : ℕ) :=
  (Ω.carrier : Set (Euc d)).indicator ((ramp n ∘ b.p) * q)

theorem inside (q : Euc d → ℝ) (n : ℕ) {x} (hx : x ∈ (Ω.carrier : Set _)) :
    b.cut q n =ᶠ[𝓝 x] (ramp n ∘ b.p) * q :=
  (Ω.carrier.isOpen.eventually_mem hx).mono fun _ h => indicator_of_mem h _

theorem outside (q : Euc d → ℝ) (n : ℕ) {x} (hx : x ∉ (Ω.carrier : Set _)) :
    b.cut q n =ᶠ[𝓝 x] 0 := by
  by_cases h : x ∈ closure (Ω.carrier : Set _)
  · have hb := b.boundary x ⟨h, fun h' => hx (interior_subset h')⟩
    have ht : ∀ᶠ y in 𝓝 x, rate n * b.p y < 1 :=
      (continuous_const.mul b.smooth.continuous).continuousAt
        (gt_mem_nhds (by simp [hb]))
    filter_upwards [ht] with y hy
    simp [cut, indicator, ramp_zero hy.le]
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem h] with y hy
  exact indicator_of_notMem (fun h' => hy (subset_closure h')) _

theorem support (q : Euc d → ℝ) (n : ℕ) : tsupport (b.cut q n) ⊆ Ω.carrier := by
  intro x hx
  by_contra h
  exact notMem_tsupport_iff_eventuallyEq.mpr (b.outside q n h) hx

def test (hq : ContDiff ℝ ∞ q) (n : ℕ) : Test Ω where
  toFun := b.cut q n
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ (Ω.carrier : Set _)
    · exact (((ramp_smooth n).comp b.smooth).mul hq).contDiffAt.congr_of_eventuallyEq
        (b.inside q n hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (b.outside q n hx)
  tsupport_subset' := b.support q n
  hasCompactSupport' := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_tsupport _, Ω.isBounded_carrier.subset (b.support q n)⟩

theorem exact_inside (q : Euc d → ℝ) {x} (hx : x ∈ (Ω.carrier : Set _)) :
    ∀ᶠ n in atTop, b.cut q n =ᶠ[𝓝 x] b.p * q := by
  filter_upwards [(tendsto_rate.atTop_mul_const (b.pos x hx)).eventually
    (eventually_gt_atTop 2)] with n hn
  have ht : ∀ᶠ y in 𝓝 x, 2 < rate n * b.p y :=
    (continuous_const.mul b.smooth.continuous).continuousAt (lt_mem_nhds hn)
  filter_upwards [b.inside q n hx, ht] with y hy hz
  rw [hy, Pi.mul_apply, Function.comp_apply, ramp_id hz.le]
  rfl


private theorem bounds (hq : ContDiff ℝ ∞ q) :
    ∃ C D : ℝ, ∀ n x, x ∈ (Ω.carrier : Set _) →
      ‖b.cut q n x‖ ≤ C ∧ ‖fderiv ℝ (b.cut q n) x‖ ≤ D := by
  have hK := Ω.isBounded_carrier.isCompact_closure
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuousOn b.smooth.continuous.continuousOn
  obtain ⟨Q,hQ⟩ := hK.exists_bound_of_continuousOn hq.continuous.continuousOn
  obtain ⟨U,hU⟩ := hK.exists_bound_of_continuousOn
    (b.smooth.continuous_fderiv (by simp)).continuousOn
  obtain ⟨V,hV⟩ := hK.exists_bound_of_continuousOn (hq.continuous_fderiv (by simp)).continuousOn
  let B := profile_bound.choose
  refine ⟨P*Q, P*V + Q*(B*U), fun n x hx => ?_⟩
  have hk := subset_closure hx
  have hh : ‖ramp n (b.p x)‖ ≤ P := by
    rw [Real.norm_of_nonneg (ramp_bounds n _).1]
    apply (ramp_bounds n _).2.1.trans
    rw [max_eq_left (b.pos x hx).le, ← Real.norm_of_nonneg (b.pos x hx).le]
    exact hP x hk
  have hp := (norm_nonneg _).trans hh
  have hq' := (norm_nonneg _).trans (hQ x hk)
  have h := b.inside q n hx
  have hd := ((ramp_deriv n _).comp_hasFDerivAt x
    (b.smooth.differentiable (by simp) x).hasFDerivAt).mul
    (hq.differentiable (by simp) x).hasFDerivAt
  rw [h.eq_of_nhds, h.fderiv_eq, hd.fderiv, Pi.mul_apply, Function.comp_apply, norm_mul]
  refine ⟨mul_le_mul hh (hQ x hk) (norm_nonneg _) hp, (norm_add_le ..).trans ?_⟩
  simp only [norm_smul]
  exact add_le_add (mul_le_mul hh (hV x hk) (norm_nonneg _) hp)
    (mul_le_mul (hQ x hk) (mul_le_mul (profile_bound.choose_spec.2 _) (hU x hk)
      (norm_nonneg _) (zero_le_one.trans profile_bound.choose_spec.1)) (by positivity) hq')

/-- The gradient of the realized product is its ordinary gradient a.e. in Ω. -/
theorem realization (hq : ContDiff ℝ ∞ q) :
    ∃ u : zeroGraph Ω, ⇑(valueZero Ω u) =ᵐ[Ω.measure] b.p * q ∧
      ⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
        (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (b.p * q) x) := by
  obtain ⟨C,D,h⟩ := b.bounds hq
  have ht : ∀ᵐ x ∂Ω.measure, Tendsto (fun n => b.test hq n x) atTop (𝓝 ((b.p*q) x)) := by
    filter_upwards [ae_inside Ω] with x hx
    exact tendsto_const_nhds.congr' ((b.exact_inside q hx).mono fun _ hn => hn.eq_of_nhds.symm)
  obtain ⟨v,hv,hv'⟩ := bounded_limit (fun n => valTest Ω (b.test hq n))
    (fun n => valTest_ae Ω _) (C := C)
    (fun n => (ae_inside Ω).mono fun x hx => (h n x hx).1) ht
  let T := (InnerProductSpace.toDual ℝ (Euc d)).symm
  have hg : ∀ᵐ x ∂Ω.measure, Tendsto (fun n => T (fderiv ℝ (b.test hq n) x)) atTop
      (𝓝 (T (fderiv ℝ (b.p*q) x))) := by
    filter_upwards [ae_inside Ω] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [b.exact_inside q hx] with n hn
    exact congrArg T hn.fderiv_eq.symm
  obtain ⟨g,hg,hg'⟩ := bounded_limit (fun n => gradTest Ω (b.test hq n))
    (fun n => Tent.grad_ae _) (C := D)
    (fun n => (ae_inside Ω).mono fun x hx => (T.norm_map _).le.trans (h n x hx).2) hg
  exact graph_limit (b.test hq) hv hg hv' hg'

end Bubble
end ShapeAnalysis.FEM
