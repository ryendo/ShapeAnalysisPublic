import ShapeAnalysis.Schrodinger.WaterForce

/-! Near an optimizing nuclear geometry, the electronic force can be
sampled at essentially the original energy, even when the infimum over
admissible waves is not attained. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

variable {x : Space} {u : Wave 10}

theorem push_continuous (hx : x ∈ shapes) :
    ContinuousAt (fun r => push (stretchOH x r)) (x 1) := by
  have hc : Continuous (fun r => hh (stretchOH x r)) := by
    change Continuous (fun r => ‖(system x).pos 1 - (system (stretchOH x r)).pos 2‖)
    simp_rw [stretch_pos]
    fun_prop
  change ContinuousAt (fun r => r^2 * (r-x 0*angleCos x) / hh (stretchOH x r)^3) (x 1)
  apply ContinuousAt.div (by fun_prop) (hc.continuousAt.pow 3)
  change hh (stretchOH x (x 1))^3 ≠ 0
  rw [stretch_self]
  exact pow_ne_zero 3 (hh_pos hx).ne'

private theorem penalty_deriv (x : Space) {r : ℝ} (hr : stretchOH x r ∈ shapes)
    (hu : Trial spin u) :
    HasDerivAt (fun t => energy (system (stretchOH x t)) u + (t-x 1)^2)
      ((response (stretchOH x r) u - push (stretchOH x r))/r^2 + 2*(r-x 1)) r := by
  have hh : HasDerivAt (fun t : ℝ => (t-x 1)^2) (2*(r-x 1)) r := by
    simpa using! ((hasDerivAt_id' r).sub_const (x 1)).pow 2
  exact (energy_deriv hr hu).add hh

/-- A near-minimal trial admits a nearby radius with an exact penalized
force balance. The electronic state and angle stay fixed. -/
theorem force_radius (hx : x ∈ shapes) (hm : IsMinOn value shapes x)
    (hu : Trial spin u) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ r ∈ closedBall (x 1) δ, stretchOH x r ∈ shapes)
    (he : energy (system x) u < optimum + δ^2) :
    ∃ r ∈ ball (x 1) δ, stretchOH x r ∈ shapes ∧
      energy (system (stretchOH x r)) u + (r-x 1)^2 ≤ energy (system x) u ∧
      response (stretchOH x r) u = push (stretchOH x r) - 2*(r-x 1)*r^2 := by
  let g := fun r => energy (system (stretchOH x r)) u + (r-x 1)^2
  have hc : ContinuousOn g (closedBall (x 1) δ) :=
    fun r hr => (penalty_deriv x (hs r hr) hu).continuousAt.continuousWithinAt
  have hx' := mem_closedBall_self (x := x 1) hd.le
  obtain ⟨r,hr,hg⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,hx'⟩ hc
  have hle : g r ≤ g (x 1) := hg hx'
  have h0 : g (x 1) = energy (system x) u := by simp [g,stretch_self]
  rw [h0] at hle
  have hv := hs r hr
  have hl : optimum ≤ energy (system (stretchOH x r)) u :=
    ((optimal_iff hx).mp hm).symm.trans_le
      ((show value x ≤ value (stretchOH x r) from hm hv).trans (BO.upper _ (value_spec hv) hu))
  have hi : r ∈ ball (x 1) δ := by
    rw [mem_ball,Real.dist_eq]
    have hb : (r-x 1)^2 < δ^2 := by unfold g at hle; linarith only [he,hl,hle]
    by_contra! hn
    exact hb.not_ge (by simpa using pow_le_pow_left₀ hd.le hn 2)
  refine ⟨r,hi,hv,hle,?_⟩
  have hloc := hg.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall)
  have hz := hloc.hasDerivAt_eq_zero (penalty_deriv x hv hu)
  have hp : 0 < r := hv.2.1
  field_simp at hz
  linarith only [hz]

/-- Every neighborhood of the nuclear prediction contains an electronic
response at a nearby length. The trial energy can approach the infimum
at both geometries. No spectral gap or compactness in wave space is used. -/
theorem force_limit (hx : x ∈ shapes) (hm : IsMinOn value shapes x)
    {W U : Set ℝ} (hw : W ∈ 𝓝 (x 1)) (hu : U ∈ 𝓝 (push x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ W, ∃ v, Trial spin v ∧ stretchOH x r ∈ shapes ∧
      energy (system x) v < optimum + ε ∧
      energy (system (stretchOH x r)) v ≤ energy (system x) v ∧
      response (stretchOH x r) v ∈ U := by
  let f := fun r => push (stretchOH x r) - 2*(r-x 1)*r^2
  have ht : Tendsto f (𝓝 (x 1)) (𝓝 (push x)) := by
    have hc : ContinuousAt f (x 1) := (push_continuous hx).sub (by fun_prop)
    simpa [f,stretch_self] using hc.tendsto
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (stretch_near hx) (inter_mem hw (ht hu)))
  have hv : value x < optimum + min ε (δ^2) := by
    rw [(optimal_iff hx).mp hm]
    exact lt_add_of_pos_right _ (lt_min hε (sq_pos_of_pos hδ))
  obtain ⟨_,⟨v,hv',rfl⟩,_,he⟩ := (value_spec hx).2.2.exists_between hv
  have he' := he.trans_le (add_le_add_right (min_le_right _ _) _)
  obtain ⟨r,hr,hy,hb,hf⟩ := force_radius hx hm hv' hδ (fun _ h => (hs h).1) he'
  obtain ⟨_,hw',hf'⟩ := hs (ball_subset_closedBall hr)
  exact ⟨r,hw',v,hv',hy,he.trans_le (add_le_add_right (min_le_left _ _) _),
    (le_add_of_nonneg_right (sq_nonneg _)).trans hb, by rw [hf]; exact hf'⟩


/-- At a right endpoint a minimum gives a nonpositive left derivative. -/
private theorem inward {g : ℝ → ℝ} {a b r q : ℝ} (ha : a < r) (hb : r ≤ b)
    (hm : IsMinOn g (Icc a b) r) (hd : HasDerivAt g q r) : q ≤ 0 := by
  have h : Tendsto (fun t : ℝ => t⁻¹ • (g (r+t) - g r)) (𝓝[<] 0) (𝓝 q) :=
    hd.tendsto_slope_zero.mono_left (nhdsWithin_mono _ (fun _ ht => (mem_Iio.mp ht).ne))
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show a-r < 0 by linarith))] with t ht ht'
  have ht0 := mem_Iio.mp ht
  have hh : g r ≤ g (r+t) := hm ⟨by linarith,by linarith⟩
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0.le) (sub_nonneg.mpr hh)

/-- A cap minimizer admits arbitrarily accurate trials with outward
radial response at most the nuclear prediction plus any positive tolerance.
Only the displaced radius is restricted to stay below the cap. -/
theorem capped_force {B : ℝ} (hx : x ∈ boundedShapes B)
    (hm : IsMinOn value (boundedShapes B) x) {W : Set ℝ} (hw : W ∈ 𝓝 (x 1))
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ r ∈ W, r ≤ x 1 ∧ ∃ v, Trial spin v ∧ stretchOH x r ∈ boundedShapes B ∧
      energy (system x) v < value x + ε ∧
      energy (system (stretchOH x r)) v ≤ energy (system x) v ∧
      response (stretchOH x r) v < push x + γ := by
  let f := fun r => push (stretchOH x r) - 2*(r-x 1)*r^2
  have ht : Tendsto f (𝓝 (x 1)) (𝓝 (push x)) := by
    have hc : ContinuousAt f (x 1) := (push_continuous hx.1).sub (by fun_prop)
    simpa [f,stretch_self] using hc.tendsto
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (stretch_near hx.1) (inter_mem hw (ht.eventually
      (gt_mem_nhds (lt_add_of_pos_right (push x) hγ)))))
  have hb (r) (hr : r ∈ Icc (x 1-δ) (x 1)) : r ∈ closedBall (x 1) δ := by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith [hr.1,hr.2]
  obtain ⟨_,⟨v,hv,rfl⟩,_,he⟩ := (value_spec hx.1).2.2.exists_between
    (lt_add_of_pos_right (value x) (lt_min hε (sq_pos_of_pos hδ)))
  let g := fun r => energy (system (stretchOH x r)) v + (r-x 1)^2
  have hc : ContinuousOn g (Icc (x 1-δ) (x 1)) :=
    fun r hr => (penalty_deriv x (hs (hb r hr)).1 hv).continuousAt.continuousWithinAt
  have hx' : x 1 ∈ Icc (x 1-δ) (x 1) := ⟨by linarith,le_rfl⟩
  obtain ⟨r,hr,hg⟩ := isCompact_Icc.exists_isMinOn ⟨_,hx'⟩ hc
  obtain ⟨hy,hrw,hf⟩ := hs (hb r hr)
  have hcap : stretchOH x r ∈ boundedShapes B := ⟨hy,hx.2.1,hr.2.trans hx.2.2⟩
  have hle : g r ≤ g (x 1) := hg hx'
  have h0 : g (x 1) = energy (system x) v := by simp [g,stretch_self]
  rw [h0] at hle
  have hl := (show value x ≤ value (stretchOH x r) from hm hcap).trans
    (BO.upper _ (value_spec hy) hv)
  have he' := he.trans_le (add_le_add_right (min_le_right _ _) _)
  have hlt : x 1-δ < r := by
    by_contra! hn
    have hh := pow_le_pow_left₀ hδ.le (show δ ≤ x 1-r by linarith) 2
    unfold g at hle
    linarith only [hle,hh,hl,he']
  refine ⟨r,hrw,hr.2,v,hv,hcap,he.trans_le (add_le_add_right (min_le_left _ _) _),
    (le_add_of_nonneg_right (sq_nonneg _)).trans hle,lt_of_le_of_lt ?_ hf⟩
  have hz := inward hlt hr.2 hg (penalty_deriv x hy hv)
  have hp : 0 < r := hy.2.1
  field_simp at hz
  unfold f
  linarith only [hz]

end ShapeAnalysis.Schrodinger.Water
