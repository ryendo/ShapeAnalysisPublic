import ShapeAnalysis.Numerics.FEM.Galerkin
import ShapeAnalysis.Numerics.FEM.P1Interpolation

/-! Density and uniform convergence of the energy projection on a triangle. -/
noncomputable section
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open ShapeAnalysis.FEM.Lattice
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

private theorem test_approx (φ : Test F.dom) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ n, ∀ E : Numbering d n, E.Full →
      ‖gradZero F.dom (F.interpolate E (F.samples E φ)) - gradTest F.dom φ‖ < ε := by
  have hb : F.VanishesOnEdges φ := fun x _ hx =>
    image_eq_zero_of_notMem_tsupport fun ht => hx (φ.tsupport_subset ht)
  let D := Metric.diam (range F.vertex)
  have hd (i j) : ‖F.vertex i - F.vertex j‖ ≤ D := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (finite_range F.vertex).isBounded
      (mem_range_self _) (mem_range_self _)
  let C := ∫ x, Cell.curvature φ x ∂F.dom.measure
  have hlim : Tendsto (fun d : ℕ => F.p1Cost D / 4^d * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := F.p1Cost D)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4))).mul_const C
  filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos he))] with d h n E hE
  have ha := F.interpolation_sq hE hb φ.contDiff hd (Tent.grad_ae φ)
  exact lt_of_pow_lt_pow_left₀ 2 he.le (ha.trans_lt h)

/-- Every graph element admits energy approximants at every sufficiently
fine depth, uniformly in the ordering of the interior vertices. -/
theorem energy_approx (u : zeroGraph F.dom) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ n, ∀ E : Numbering d n, E.Full →
      ∃ z, ‖gradZero F.dom u - gradZero F.dom (F.interpolate E z)‖ < ε := by
  obtain ⟨_,⟨φ,rfl⟩,hφ⟩ := Metric.mem_closure_iff.mp (SpecGeo.Pullback.dense F.dom u)
    (ε/2) (half_pos he)
  have hh : ‖gradZero F.dom u - gradTest F.dom φ‖ < ε/2 := by
    rw [dist_eq_norm] at hφ
    let w := u - SpecGeo.Pullback.trialMap F.dom φ
    have H : ‖gradZero F.dom w‖ ≤ ‖w‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (SpecGeo.Pullback.norm_sq w).symm
    unfold w at H
    rw [map_sub] at H
    exact H.trans_lt hφ
  filter_upwards [F.test_approx φ (half_pos he)] with d h n E hE
  refine ⟨F.samples E φ,lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (gradTest F.dom φ) _) ?_⟩
  rw [norm_sub_rev (gradTest F.dom φ)]
  exact (add_lt_add hh (h n E hE)).trans_eq (add_halves ε)

private theorem unit_obstruction {d n : ℕ} (E : Numbering d n) {ε : ℝ} (he : 0 < ε)
    (h : ¬(F.p1 E).ErrorBound ε) :
    ∃ w : zeroGraph F.dom, ‖valueZero F.dom w‖ = 1 ∧ ε * ‖gradZero F.dom w‖ < 1 ∧
      ∀ z, inner ℝ (gradZero F.dom (F.interpolate E z)) (gradZero F.dom w) = 0 := by
  unfold Verified.Conforming.ErrorBound at h
  push Not at h
  obtain ⟨v,hv,ha⟩ := h
  have hp : 0 < ‖valueZero F.dom v‖ := lt_of_le_of_lt (by positivity) ha
  refine ⟨‖valueZero F.dom v‖⁻¹ • v,?_,?_,?_⟩
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_left_comm,
      inv_mul_lt_iff₀ hp,mul_one]
    exact ha
  · intro z
    rw [map_smul,real_inner_smul_right,show inner ℝ (gradZero F.dom (F.interpolate E z)) (gradZero F.dom v) = 0 from hv z,mul_zero]

private theorem small_pairing {w : zeroGraph F.dom} {ε : ℝ}
    (hw : ε * ‖gradZero F.dom w‖ < 1)
    {g : EuclideanL2 F.dom} {v : zeroGraph F.dom}
    (ho : inner ℝ (gradZero F.dom v) (gradZero F.dom w) = 0)
    (hv : ‖gradZero F.dom (SpecGeo.poisson F.dom g) - gradZero F.dom v‖ < ε / 2) :
    inner ℝ g (valueZero F.dom w) < 1/2 := by
  have h := (abs_real_inner_le_norm
    (gradZero F.dom (SpecGeo.poisson F.dom g) - gradZero F.dom v) (gradZero F.dom w)).trans
      (mul_le_mul_of_nonneg_right hv.le (norm_nonneg _))
  rw [inner_sub_left,ho,sub_zero,SpecGeo.poisson_spec] at h
  exact ((le_abs_self _).trans h).trans_lt (by linarith)

/-- Rellich compactness reduces uniform L² control to finitely many Poisson
problems. No estimate on second derivatives of weak solutions is used. -/
theorem p1_error_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ n, ∀ E : Numbering d n, E.Full → (F.p1 E).ErrorBound ε := by
  have hc : ∃ K, IsCompact K ∧ valueZero F.dom '' Metric.closedBall 0 (1 + 1/ε) ⊆ K := by
    let _ := realization F.dom
    exact (compact_zero F.dom).image_closedBall_subset_compact
      (f := (realization F.dom).toL2H10.toLinearMap) _
  obtain ⟨K,hK,hsub⟩ := hc
  obtain ⟨S,_,hS,hcover⟩ := hK.finite_cover_balls (by norm_num : (0:ℝ) < 1/2)
  have hA : ∀ᶠ d : ℕ in atTop, ∀ g ∈ S, ∀ n, ∀ E : Numbering d n, E.Full →
      ∃ z, ‖gradZero F.dom (SpecGeo.poisson F.dom g) -
        gradZero F.dom (F.interpolate E z)‖ < ε/2 :=
    (eventually_all_finite hS).mpr fun g _ => F.energy_approx _ (half_pos he)
  filter_upwards [hA] with d h n E hE
  by_contra hn
  obtain ⟨w,hw,hg,ho⟩ := F.unit_obstruction E he hn
  have hb : w ∈ Metric.closedBall (0 : zeroGraph F.dom) (1+1/ε) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_of_sq_le_sq _ (by positivity)
    have hle := (lt_div_iff₀ he).mpr ((mul_comm _ _).trans_lt hg)
    refine (SpecGeo.Pullback.norm_sq w).trans_le ?_
    rw [hw]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle.le 2,one_div_pos.mpr he]
  have hk : valueZero F.dom w ∈ K := hsub ⟨w,hb,rfl⟩
  obtain ⟨g,hgS,hm⟩ := mem_iUnion₂.mp (hcover hk)
  obtain ⟨z,hz⟩ := h g hgS n E hE
  have hp := F.small_pairing hg (ho z) hz
  have hdist := Metric.mem_ball.mp hm
  rw [dist_eq_norm] at hdist
  have hq := abs_real_inner_le_norm (valueZero F.dom w - g) (valueZero F.dom w)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,hw,mul_one] at hq
  linarith [(le_abs_self _).trans hq]

theorem enumerated_error_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (F.p1 (enumerate d)).ErrorBound ε :=
  (F.p1_error_eventually he).mono fun d h => h _ _ (enumerate_full d)

/-- Uniform convergence on the unit ball of loads, in the L² operator norm. -/
theorem inverse_tendsto :
    Tendsto (fun d => (F.p1 (enumerate d)).discreteInverse) atTop
      (𝓝 (Verified.Conforming.inverseDirichlet F.dom)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs := half_pos he
  filter_upwards [F.enumerated_error_eventually (Real.sqrt_pos.mpr hs)] with d hd
  rw [dist_comm,dist_eq_norm]
  have h := ((F.p1 (enumerate d)).error_iff_opNorm (Real.sqrt_nonneg _)).mp hd
  rw [Real.sq_sqrt hs.le] at h
  exact h.trans_lt (half_lt_self he)

end ShapeAnalysis.FEM.Frame
