import TriangleSimplicity.FirstInterior
noncomputable section
open ShapeAnalysis ShapeAnalysis.FEM ShapeAnalysis.Triangle
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.First

/-! Sign rigidity without a regularity or maximum principle hypothesis. -/
variable {T : Triangle}

/-- A positive part in the limit persists with a fixed margin on a set of
positive measure, uniformly in a tail of the approximating sequence. -/
theorem persistent {u : Plane → ℝ} {f : ℕ → Plane → ℝ} (hc : ∀ n, Continuous (f n))
    (hu : ∀ᵐ x ∂(domain T).measure, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hp : ¬ ∀ᵐ x ∂(domain T).measure, u x ≤ 0) :
    ∃ (S : Set Plane) (r : ℝ), 0 < r ∧ MeasurableSet S ∧ 0 < volume S ∧
      S ⊆ core T r ∧ ∀ᶠ n in atTop, ∀ x ∈ S, r < f n x := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  let A (n : ℕ) := core T (e n) ∩ ⋂ j : ℕ, {x : Plane | e n < f (n+j) x}
  have hme (n) : MeasurableSet (A n) :=
    (core_open T).measurableSet.inter (MeasurableSet.iInter fun j =>
      (isOpen_lt continuous_const (hc (n+j))).measurableSet)
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hgood : ∃ n, 0 < volume (A n) := by
    by_contra! h
    have hn : (domain T).measure (⋃ i, A i) = 0 :=
      measure_iUnion_null fun i => le_antisymm
        ((Measure.restrict_le_self _).trans (h i)) (bot_le)
    have ha : ∀ᵐ x ∂(domain T).measure, x ∉ ⋃ i, A i := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hn
    apply hp
    filter_upwards [hu,ha,ae_inside (domain T)] with x hx he hi
    by_contra! hl
    have hd : ∀ᶠ n in atTop, x ∈ core T (e n) := by
      simp only [core_iff,eventually_all]
      exact fun i => ht.eventually (gt_mem_nhds (T.frame.mem_region.mp hi i))
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually_const_lt (show u x/2 < u x by linarith))
    obtain ⟨n,hn,h₁,h₂⟩ := (hd.and ((ht.eventually (gt_mem_nhds (half_pos hl))).and
        (eventually_ge_atTop N))).exists
    exact he (mem_iUnion.mpr ⟨n,hn,mem_iInter.mpr (fun j => h₁.trans (hN (n+j) (by omega)))⟩)
  obtain ⟨n,hn⟩ := hgood
  refine ⟨A n,e n,by unfold e; positivity,hme n,hn,inter_subset_left,?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm x hx
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact mem_iInter.mp hx.2 j

private theorem large_on {S : Set Plane} {r b : ℝ}
    (hm : MeasurableSet S) (hs : 0 < volume S) (hr : 0 < r) (hb : 0 < b)
    (hsub : S ⊆ core T b) (C : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ (v : Plane → ℝ), Continuous v → (∀ x ∈ S, r < v x) →
      ∀ a : ℝ, a ≤ 0 → C < ∫ x in core T b, (arsinh (k*v x)-a)^2 := by
  have hf := (region_bounded T).measure_lt_top (μ := volume)
  have hs' := lt_of_le_of_lt (measure_mono (hsub.trans (core_sub T hb))) hf
  have hv : 0 < volume.real S := ENNReal.toReal_pos hs.ne' hs'.ne
  let D := √(|C| / volume.real S) + 1
  have hp : 0 < D := by unfold D; positivity
  have hD : C < volume.real S * D^2 := by
    have hq : |C| / volume.real S < D^2 := by
      unfold D
      nlinarith [Real.sq_sqrt (show 0 ≤ |C| / volume.real S by positivity),
        Real.sqrt_nonneg (|C| / volume.real S)]
    rw [mul_comm]
    exact (le_abs_self _).trans_lt ((div_lt_iff₀ hv).mp hq)
  filter_upwards [eventually_gt_atTop (sinh D/r),eventually_gt_atTop (0:ℝ)] with k hk hk' v hv' h a ha
  let F := fun x => (arsinh (k*v x)-a)^2
  have hi : Integrable F (domain T).measure := int_cont (domain T) (f := F) (((continuous_const.mul hv').arsinh.sub continuous_const).pow 2)
  have he : Integrable F (volume.restrict (core T b)) :=
    hi.mono_measure (Measure.restrict_mono_set volume (core_sub T hb))
  have hj := he.mono_measure (Measure.restrict_mono_set volume hsub)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine hD.trans_le (le_trans ?_ (integral_mono_measure
    (Measure.restrict_mono_set volume hsub) (Eventually.of_forall fun x => sq_nonneg _) he))
  rw [← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrable_const _) hj ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  have hl := ((div_lt_iff₀ hr).mp hk).le.trans (mul_le_mul_of_nonneg_left (h x hx).le hk'.le)
  have hh := Real.arsinh_le_arsinh.mpr hl
  rw [Real.arsinh_sinh] at hh
  exact pow_le_pow_left₀ hp.le (show D ≤ arsinh (k*v x)-a by linarith) 2

theorem one_sign {u : Plane → ℝ} (f : ℕ → Test (domain T))
    (hu : ∀ᵐ x ∂(domain T).measure, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hs : ∀ k : ℝ, ∀ᶠ n in atTop,
      dir (k • f n) - SpecGeo.level (domain T) 1 * total (k • f n) ≤ 1) :
    (∀ᵐ x ∂(domain T).measure, u x ≤ 0) ∨ (∀ᵐ x ∂(domain T).measure, 0 ≤ u x) := by
  by_contra hn
  replace hn := not_or.mp hn
  obtain ⟨P,p,hp,hP,hP',hsP,hfP⟩ := persistent (f := fun i => ⇑(f i))
    (fun i => (f i).contDiff.continuous) hu hn.1
  have hv : ∀ᵐ x ∂(domain T).measure, Tendsto (fun n => -f n x) atTop (𝓝 (-u x)) :=
    hu.mono fun _ h => h.neg
  obtain ⟨N,q,hq,hN,hN',hsN,hfN⟩ := persistent (f := fun i x => -f i x)
    (fun i => (f i).contDiff.continuous.neg) hv (by simpa using hn.2)
  have a : P ⊆ core T (min p q) := fun x h => (core_iff _).mpr fun i =>
    (min_le_left p q).trans_lt ((core_iff _).mp (hsP h) i)
  have b : N ⊆ core T (min p q) := fun x h => (core_iff _).mpr fun i =>
    (min_le_right p q).trans_lt ((core_iff _).mp (hsN h) i)
  have h := lt_min hp hq
  obtain ⟨C,hC⟩ := uniform T h ((nonempty_of_measure_ne_zero hP'.ne').mono a)
  obtain ⟨k,hk,hk'⟩ := ((large_on hP hP' hp h a C).and (large_on hN hN' hq h b C)).exists
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hs k).and (hfP.and hfN)).exists
  obtain ⟨m,hm⟩ := hC _ h₁
  change (∫ x in core T (min p q), (arsinh (k*f n x)-m)^2) ≤ C at hm
  rcases le_total m 0 with h0|h0
  · exact (hk _ (f n).contDiff.continuous h₂ _ h0).not_ge hm
  have h' := hk' _ (f n).contDiff.continuous.neg h₃ (-m) (neg_nonpos.mpr h0)
  simp only [Pi.neg_apply,mul_neg,Real.arsinh_neg,neg_sub_neg,show ∀ z : ℝ, (m-z)^2 = (z-m)^2 by intro z; ring] at h'
  exact h'.not_ge hm

end TriangleSimplicity.First
