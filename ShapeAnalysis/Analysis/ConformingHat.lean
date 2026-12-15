import ShapeAnalysis.Analysis.Pullback
import ShapeAnalysis.Analysis.Approximation

/-! Continuous piecewise affine tents in the canonical Dirichlet space. -/
noncomputable section
open Filter Topology MeasureTheory Set SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM

variable {d : ℕ} {Ω : EuclideanDomain d}

theorem ae_inside (Ω : EuclideanDomain d) : ∀ᵐ x ∂Ω.measure, x ∈ (Ω.carrier : Set (Euc d)) :=
  ae_restrict_mem Ω.carrier.isOpen.measurableSet

theorem norm_L2_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} (u : Lp E 2 μ) {f : X → E}
    (he : ⇑u =ᵐ[μ] f) : ‖u‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

theorem bounded_limit {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ] (v : ℕ → Lp E 2 μ)
    {F : ℕ → X → E} {f : X → E} (he : ∀ n, ⇑(v n) =ᵐ[μ] F n)
    {C : ℝ} (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∃ w : Lp E 2 μ, ⇑w =ᵐ[μ] f ∧ Tendsto v atTop (𝓝 w) := by
  have hm (n) : AEStronglyMeasurable (F n) μ :=
    (Lp.aestronglyMeasurable (v n)).congr (he n)
  have hb' : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    filter_upwards [ae_all_iff.mpr hb, ht] with x h1 h2
    exact le_of_tendsto h2.norm (Eventually.of_forall h1)
  have hf := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  let w : Lp E 2 μ := (MemLp.of_bound hf C hb').toLp f
  have hw : ⇑w =ᵐ[μ] f := MemLp.coeFn_toLp _
  refine ⟨w, hw, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq (n) : ‖v n - w‖ ^ 2 = ∫ x, ‖F n x - f x‖ ^ 2 ∂μ := by
    refine norm_L2_sq _ ?_
    filter_upwards [Lp.coeFn_sub (v n) w, he n, hw] with x ha h1 h2
    rw [ha, Pi.sub_apply, h1, h2]
  have hs : Tendsto (fun n => ‖v n - w‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C+C)^2)
      (fun n => ((hm n).sub hf).norm.pow _) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [hb n, hb'] with x h1 h2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) _
    · filter_upwards [ht] with x hx
      simpa using ((hx.sub (tendsto_const_nhds (x := f x))).norm.pow 2)
  simpa using hs.sqrt

/-- A common test sequence controls both the function and its weak gradient. -/
theorem graph_limit (φ : ℕ → Test Ω) {f : Euc d → ℝ} {D : Euc d → Euc d}
    {v : Lp ℝ 2 Ω.measure} {g : Lp (Euc d) 2 Ω.measure}
    (hv : ⇑v =ᵐ[Ω.measure] f) (hg : ⇑g =ᵐ[Ω.measure] D)
    (ht : Tendsto (fun n => valTest Ω (φ n)) atTop (𝓝 v))
    (htg : Tendsto (fun n => gradTest Ω (φ n)) atTop (𝓝 g)) :
    ∃ u : zeroGraph Ω, ⇑(valueZero Ω u) =ᵐ[Ω.measure] f ∧
      ⇑(gradZero Ω u) =ᵐ[Ω.measure] D := by
  let j : Jet Ω := WithLp.toLp 2 (v,g)
  have hj : Tendsto (fun n => (smooth Ω (φ n)).val) atTop (𝓝 j) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.continuousAt.tendsto.comp
      (ht.prodMk_nhds htg)
  have hmem : j ∈ graph Ω :=
    (graph_closed Ω).mem_of_tendsto hj (Eventually.of_forall fun n => (smooth Ω (φ n)).property)
  let w : graph Ω := ⟨j, hmem⟩
  have hw : w ∈ zeroGraph Ω :=
    mem_closure_of_tendsto (show Tendsto (fun n => smooth Ω (φ n)) atTop (𝓝 w)
      from tendsto_subtype_rng.mpr hj) (Eventually.of_forall fun n => ⟨φ n, rfl⟩)
  exact ⟨⟨w, hw⟩, hv, hg⟩

/-- A positive cell cut out by affine inequalities. Values are bounded by one
on the cell. The gradient is a continuous linear functional at each point. -/
structure Tent (Ω : EuclideanDomain d) where
  height : Euc d → ℝ
  slope : Euc d → Euc d →L[ℝ] ℝ
  approx : Approx height slope
  cont : Continuous height
  inside (x) : x ∈ (Ω.carrier : Set (Euc d)) ↔ 0 < height x
  upper (x) : height x ≤ 1

namespace Tent
variable (T : Tent Ω)

def test (n : ℕ) : Test Ω where
  toFun := T.approx.cut n
  contDiff' := T.approx.cut_smooth n
  tsupport_subset' := fun x hx => (T.inside x).mpr (T.approx.cut_support T.cont n hx)
  hasCompactSupport' := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _, ?_⟩
    exact Ω.isBounded_carrier.subset (fun x hx =>
      (T.inside x).mpr (T.approx.cut_support T.cont n hx))

theorem test_bound (n : ℕ) {x} (hx : x ∈ (Ω.carrier : Set _)) : ‖T.test n x‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := T.approx.cut_bound n x ((T.inside x).mp hx)
  change ‖T.approx.cut n x‖ ≤ _
  rw [Real.norm_of_nonneg h0]
  exact h1.trans (T.upper x)

theorem grad_ae (φ : Test Ω) :
    ⇑(gradTest Ω φ) =ᵐ[Ω.measure] fun x =>
      (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ φ x) := by
  let F : TestFunction Ω.carrier (Euc d) ⊤ := TestFunction.postcompCLM
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)
  have hf : ⇑(gradTest Ω φ) =ᵐ[Ω.measure] F := BoundedContinuousFunction.coeFn_toLp 2 Ω.measure ℝ
    (TestFunction.toBoundedContinuousFunctionCLM ℝ F)
  filter_upwards [hf] with x hx
  rw [hx]
  change (InnerProductSpace.toDual ℝ (Euc d)).symm ((TestFunction.fderivCLM ℝ ⊤ ⊤ φ) x) = _
  rw [TestFunction.fderivCLM_apply_of_le φ (by simp)]

def gradient (x : Euc d) := (InnerProductSpace.toDual ℝ (Euc d)).symm (T.slope x)

/-- Both components converge in L², so the resulting function belongs to
the closure of the test functions in the graph norm. -/
theorem realization :
    ∃ u : zeroGraph Ω, ⇑(valueZero Ω u) =ᵐ[Ω.measure] T.height ∧
      ⇑(gradZero Ω u) =ᵐ[Ω.measure] T.gradient := by
  obtain ⟨v, hv, ht⟩ := bounded_limit (μ := Ω.measure) (fun n => valTest Ω (T.test n))
    (f := T.height) (fun n => valTest_ae Ω (T.test n)) (C := 1)
    (fun n => (ae_inside Ω).mono fun _ hx => T.test_bound n hx)
    ((ae_inside Ω).mono fun x hx => (T.approx.cut_limit x ((T.inside x).mp hx)).1)
  have hD (n) : ∀ᵐ x ∂Ω.measure, ‖(InnerProductSpace.toDual ℝ (Euc d)).symm
      (fderiv ℝ (T.test n) x)‖ ≤ profile_bound.choose * T.approx.C := by
    apply Eventually.of_forall
    intro x
    rw [LinearIsometryEquiv.norm_map]
    exact T.approx.cut_grad_bound n x
  have hlim : ∀ᵐ x ∂Ω.measure, Tendsto (fun n =>
      (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (T.test n) x)) atTop (𝓝 (T.gradient x)) := by
    filter_upwards [ae_inside Ω] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(T.approx.cut_limit x ((T.inside x).mp hx)).2] with n hn
    exact congrArg (InnerProductSpace.toDual ℝ (Euc d)).symm hn.symm
  obtain ⟨g, hg, htg⟩ := bounded_limit (fun n => gradTest Ω (T.test n))
    (fun n => grad_ae (T.test n)) hD hlim
  exact graph_limit T.test hv hg ht htg

end Tent
end ShapeAnalysis.FEM
