import ShapeAnalysis.Variation.Triangle
import ShapeAnalysis.Variation.UniformRemainder
import ShapeAnalysis.Spectrum.VertexBounds

/-! Strict differentiation in the chart fixing the horizontal axis. -/
noncomputable section
open Set Filter Topology SpectralGeometry
namespace ShapeAnalysis.Triangle
open SpecGeo FEM

theorem vary_continuous (T : Triangle) (k : SpectralIndex) :
    ContinuousAt (fun z => (T.vary z).eigenvalue k) 0 := by
  let δ := fun z : Plane => ‖z‖
  have hd : Continuous δ := continuous_norm
  have hz : δ 0 = 0 := norm_zero
  have hh : ∀ᶠ z in 𝓝 (0 : Plane),
      (T.vary z).eigenvalue k ∈ Icc (T.eigenvalue k / (1+δ z)^2) (T.eigenvalue k / (1-δ z)^2) := by
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (show δ 0 < 1 by simp [hz]))]
      with z h
    exact T.vary_enclosure k le_rfl h
  have hl : ContinuousAt (fun z => T.eigenvalue k / (1+δ z)^2) 0 :=
    continuousAt_const.div ((continuousAt_const.add hd.continuousAt).pow _) (by simp [hz])
  have hu : ContinuousAt (fun z => T.eigenvalue k / (1-δ z)^2) 0 :=
    continuousAt_const.div ((continuousAt_const.sub hd.continuousAt).pow _) (by simp [hz])
  have el := hl.tendsto
  have eu := hu.tendsto
  simp only [hz,add_zero,sub_zero,one_pow,div_one] at el eu
  unfold ContinuousAt
  simp only [vary_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' el eu (hh.mono fun _ h => h.1)
    (hh.mono fun _ h => h.2)

variable {T : Triangle} {a b : ℝ}

private theorem persistent_gap (n : ℕ)
    (hp : ∀ h : 0 < n, T.eigenvalue ⟨n,h⟩ < a)
    (hk : T.eigenvalue ⟨n+1,by omega⟩ ∈ Ioo a b)
    (hn : b < T.eigenvalue ⟨n+2,by omega⟩) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ z in 𝓝 (0 : Plane),
      IsolatedLevel (T.vary z).domain ⟨n+1,by omega⟩ a b ∧
      RelativeGap ((T.vary z).eigenvalue ⟨n+1,by omega⟩) a b κ := by
  let k : SpectralIndex := ⟨n+1,by omega⟩
  have iso := IsolatedLevel.of_neighbors T.domain n (fun h => (hp h).le) hk hn
  obtain ⟨c,hc⟩ := iso.relative
  have lo : (1+c)*a ≤ (1-c)*T.eigenvalue k := hc.low
  have hi : (1+c)*T.eigenvalue k ≤ (1-c)*b := hc.high
  let f := fun z => (T.vary z).eigenvalue k
  have ef : f 0 = T.eigenvalue k := by simp [f]
  have ea : a < T.eigenvalue k := hk.1
  have eb : T.eigenvalue k < b := hk.2
  have h₁ : (1+c/2)*a < (1-c/2)*f 0 := by rw [ef]; linarith
  have h₂ : (1+c/2)*f 0 < (1-c/2)*b := by rw [ef]; linarith
  have hf : ContinuousAt f 0 := vary_continuous T k
  have hprev : ∀ᶠ z in 𝓝 (0 : Plane), ∀ h : 0 < n, (T.vary z).eigenvalue ⟨n,h⟩ ≤ a := by
    by_cases h : 0 < n
    · filter_upwards [(vary_continuous T ⟨n,h⟩).eventually
        (gt_mem_nhds (by simpa using hp h : (T.vary 0).eigenvalue ⟨n,h⟩ < a))] with z he
      exact fun _ => le_of_lt he
    · exact Eventually.of_forall fun _ h' => (h h').elim
  refine ⟨c/2,half_pos hc.pos,by linarith [hc.small],?_⟩
  filter_upwards [hprev, hf.eventually (Ioo_mem_nhds (ef.symm ▸ ea) (ef.symm ▸ eb)),
    (vary_continuous T ⟨n+2,by omega⟩).eventually
      (lt_mem_nhds (by simpa using hn : b < (T.vary 0).eigenvalue ⟨n+2,Nat.succ_pos _⟩)),
    (continuousAt_const.mul hf).eventually (lt_mem_nhds h₁),
    (continuousAt_const.mul hf).eventually (gt_mem_nhds h₂)] with z h₃ h₄ h₅ h₆ h₇
  exact ⟨IsolatedLevel.of_neighbors _ n h₃ h₄ h₅,
    half_pos hc.pos,by linarith [hc.small],le_of_lt h₆,le_of_lt h₇⟩

theorem vary_rebase (T : Triangle) {x y : Plane} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hp : 0 < 1+y 1) (hs : ‖velocity ((1+y 1)⁻¹ • (x-y))‖ < 1) :
    T.vary x = (T.vary y).deform (velocity ((1+y 1)⁻¹ • (x-y))) := by
  apply Affine.Simplex.ext
  intro i
  rw [deform_vertex _ hs,velocity_apply,vary_vertex _ hx,vary_vertex _ hy]
  have he : (T.points i + T.points i 1 • y) 1 = T.points i 1 * (1+y 1) := by
    simp [PiLp.add_apply,PiLp.smul_apply]; ring
  rw [he,smul_smul,mul_inv_cancel_right₀ hp.ne',smul_sub]
  abel

theorem vary_strict (n : ℕ)
    (hp : ∀ h : 0 < n, T.eigenvalue ⟨n,h⟩ < a)
    (hk : T.eigenvalue ⟨n+1,by omega⟩ ∈ Ioo a b)
    (hn : b < T.eigenvalue ⟨n+2,by omega⟩) :
    let f := fun z => (T.vary z).eigenvalue ⟨n+1,by omega⟩
    HasStrictFDerivAt f (fderiv ℝ f 0) 0 := by
  let k : SpectralIndex := ⟨n+1,Nat.succ_pos _⟩
  obtain ⟨κ,hκ,hκ',hg⟩ := persistent_gap n hp hk hn
  have hb := (T.eigenvalue_pos k).trans hk.2
  have hz : ∀ᶠ y in 𝓝 (0 : Plane), 1/2 < 1 + y 1 :=
    (show Continuous (fun y : Plane => 1 + y 1) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by norm_num))
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff_ball.mp (hg.and hz)
  let r := min s (κ/48)
  have hr : 0 < r := lt_min hs (by positivity)
  have he : r ≤ κ/48 := min_le_right _ _
  apply strict_of_uniform_remainder hr (show 0 < (8+72/κ)*b*4 by positivity)
  intro y hy
  obtain ⟨⟨iso,gap⟩,hd⟩ := hs' (y := y) (by
    rw [Metric.mem_ball,dist_zero_right]
    exact hy.trans_le (min_le_left _ _))
  obtain ⟨u,hu⟩ := unitMode_exists (T.vary y).domain k
  let t := (1+y 1)⁻¹
  have hd' : 0 < 1 + y 1 := by linarith
  have ht : t ≤ 2 := by
    rw [show t = 1 / (1+y 1) by simp [t], div_le_iff₀ hd']
    linarith
  refine ⟨(affineDifferential u).comp (velocity.comp (t • ContinuousLinearMap.id ℝ Plane)),?_⟩
  intro x hx
  let A := velocity (t • (x-y))
  have ha : ‖A‖ ≤ 2*‖x-y‖ := by
    apply (velocity_bound _).trans
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ t from (inv_pos.mpr hd').le)]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hl : 12*‖A‖ ≤ κ := by linarith [norm_sub_le x y]
  have hi : ‖A‖ < 1 := by linarith
  have hw := deform_expansion (T := T.vary y) iso hu gap hl
  have heq := vary_rebase T (x := x) (y := y) (by linarith) (by linarith) hd' hi
  rw [← heq] at hw
  refine hw.trans ?_
  have hyb : (T.vary y).eigenvalue k ≤ b := iso.right.le
  rw [mul_assoc _ 4,← show (2:ℝ)^2 = 4 by norm_num,← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hyb (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by positivity) (by positivity)

end ShapeAnalysis.Triangle
