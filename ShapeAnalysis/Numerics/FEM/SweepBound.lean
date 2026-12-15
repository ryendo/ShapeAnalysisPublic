import ShapeAnalysis.Numerics.FEM.Sweep

/-! A uniform operator norm bound for a line integral of any cell load.
The extension by zero is essential for translation on the whole plane. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Sweep
variable {Ω : EuclideanDomain 2} {m : ℕ} (s : Sweep Ω) (S : Cells Ω m)

def source (z : Fin m → ℝ) (x : Plane) :=
  ∑ i, z i * hit (Ω := Ω) (S.cell i).carrier x

theorem source_measurable (z) : Measurable (source S z) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
    (measurable_const.indicator ((S.cell i).carrier.isOpen.measurableSet.inter
      Ω.carrier.isOpen.measurableSet))

private theorem source_bound (z) (x) : ‖source S z x‖ ≤ ∑ i, ‖z i‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hit_bound _ _)

theorem source_ae (z) : ⇑(S.load z) =ᵐ[Ω.measure] source S z := by
  have h (i) : ⇑(z i • S.basis i) =ᵐ[Ω.measure]
      fun x => z i * hit (Ω := Ω) (S.cell i).carrier x := by
    have e : ⇑(S.basis i) =ᵐ[Ω.measure]
        ((S.cell i).carrier : Set Plane).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    filter_upwards [e,Lp.coeFn_smul (z i) (S.basis i),ae_inside Ω] with x hx hy hz
    rw [hy,Pi.smul_apply,hx]
    by_cases hu : x ∈ ((S.cell i).carrier : Set Plane)
    · rw [indicator_of_mem hu,hit,indicator_of_mem (show x ∈ ((S.cell i).carrier : Set Plane) ∩
        (Ω.carrier : Set Plane) from ⟨hu,hz⟩)]
      rfl
    rw [indicator_of_notMem hu,hit,indicator_of_notMem (show x ∉ ((S.cell i).carrier : Set Plane) ∩
      (Ω.carrier : Set Plane) from fun h => hu h.1)]
    rfl
  rw [S.load_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => z i • S.basis i),
    ae_all_iff.mpr h] with x hx hy
  rw [hx,Finset.sum_apply]
  simp only [hy,source]

private theorem ext_square (z) :
    Integrable (fun x => source S z x ^ 2) ∧
      (∫ x, source S z x ^ 2) = ‖S.load z‖^2 := by
  let f := fun x => source S z x ^ 2
  have hi : Integrable f Ω.measure := by
    refine Integrable.of_bound ((source_measurable S z).pow_const 2).aestronglyMeasurable
      ((∑ i, ‖z i‖)^2) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (source_bound S z x) _
  have he : f = (Ω.carrier : Set Plane).indicator f := by
    ext x
    by_cases hx : x ∈ (Ω.carrier : Set Plane)
    · exact (indicator_of_mem hx f).symm
    simp [f,source,hit,indicator,hx]
  constructor
  · change Integrable f
    rw [he,integrable_indicator_iff Ω.carrier.isOpen.measurableSet]
    exact hi
  change (∫ x, f x) = _
  rw [he,integral_indicator Ω.carrier.isOpen.measurableSet,norm_L2_sq _ (source_ae S z)]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

private theorem hit_int (i : Fin m) (x : Plane) :
    Integrable (fun t : ℝ => hit (Ω := Ω) (S.cell i).carrier (x+t • s.v))
      (volume.restrict (Ioc 0 s.length)) := by
  have hm : Measurable (hit (Ω := Ω) (S.cell i).carrier) :=
    measurable_const.indicator ((S.cell i).carrier.isOpen.measurableSet.inter
      Ω.carrier.isOpen.measurableSet)
  exact Integrable.of_bound (hm.comp (show Continuous (fun t : ℝ => x+t • s.v) by
    fun_prop).measurable).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => hit_bound _ _)

theorem as_integral (z) : ⇑(s.flux S z) =ᵐ[Ω.measure]
    fun x => (∫ t in Ioc 0 s.length, source S z (x+t • s.v)) • s.v := by
  let c (i : Fin m) := s.column (S.cell i).carrier.isOpen.measurableSet
  have h (i) : ⇑(z i • c i) =ᵐ[Ω.measure] fun x =>
      (z i * s.coeff (S.cell i).carrier x) • s.v := by
    filter_upwards [s.column_ae (S.cell i).carrier.isOpen.measurableSet,
      Lp.coeFn_smul (z i) (c i)] with x hx hy
    change c i x = _ at hx
    rw [hy,Pi.smul_apply,hx,mul_smul]
  rw [flux,LinearMap.sum_apply]
  change ⇑(∑ i, z i • c i) =ᵐ[Ω.measure] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => z i • c i),ae_all_iff.mpr h] with x hx he
  unfold source
  rw [hx,Finset.sum_apply,integral_finsetSum _ (fun i _ => (s.hit_int S i x).const_mul (z i))]
  simp only [he,coeff,integral_const_mul,Finset.sum_smul]

private theorem length_eq :
    (volume.restrict (Ioc 0 s.length)).real Set.univ = s.length := by
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
    Real.volume_real_Ioc,sub_zero,max_eq_left s.nonneg]

private theorem integral_sq {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Ioc 0 s.length)))
    (hg₂ : Integrable (fun t => g t ^ 2) (volume.restrict (Ioc 0 s.length))) :
    (∫ t in Ioc 0 s.length, g t)^2 ≤ s.length * ∫ t in Ioc 0 s.length, g t ^ 2 := by
  have hp : 0 < s.length := by
    obtain ⟨x,hx⟩ := Ω.nonempty_carrier
    exact s.nonneg.lt_of_ne fun h => s.exits x hx (by simpa [← h] using hx)
  let u := ∫ t in Ioc 0 s.length, g t
  have h := integral_mono ((hg.const_mul (2*u*s.length)).sub (integrable_const (u^2)))
    (hg₂.const_mul (s.length^2)) (by
      intro t
      change 2*u*s.length * g t - u^2 ≤ s.length^2 * g t^2
      nlinarith only [sq_nonneg (u-s.length*g t)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,s.length_eq,smul_eq_mul,integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hp
  unfold u at h
  linarith only [h]

/-- Uniform in the number, shape and size of the load cells. -/
theorem flux_bound (z) :
    ‖s.flux S z‖^2 ≤ (s.length * ‖s.v‖)^2 * ‖S.load z‖^2 := by
  let μ := volume.restrict (Ioc 0 s.length)
  let g (x : Plane) (t : ℝ) := source S z (x + t • s.v)
  let f (x : Plane) (t : ℝ) := g x t ^ 2
  have hm : Measurable (Function.uncurry g) := (source_measurable S z).comp
    (show Continuous (fun p : Plane × ℝ => p.1 + p.2 • s.v) by fun_prop).measurable
  have hf : Integrable (Function.uncurry f) (Ω.measure.prod μ) := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((∑ i, ‖z i‖)^2)
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖g p.1 p.2 ^ 2‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (source_bound S z _) _
  have ht (t : ℝ) : (∫ x, f x t ∂Ω.measure) ≤ ‖S.load z‖^2 := by
    obtain ⟨hi,he⟩ := ext_square S z
    exact (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hi.comp_add_right (t • s.v))).trans_eq
        ((integral_add_right_eq_self _ _).trans he)
  have h := integral_mono hf.integral_prod_right (integrable_const (‖S.load z‖^2)) ht
  change (∫ t, ∫ x, f x t ∂Ω.measure ∂μ) ≤ _ at h
  rw [← integral_integral_swap hf,integral_const,s.length_eq,smul_eq_mul] at h
  have hl : Integrable (fun x => ‖(∫ t, g x t ∂μ) • s.v‖^2) Ω.measure :=
    MemLp.integrable_norm_pow (p := 2)
      (by simpa using (Lp.memLp (s.flux S z)).ae_eq (s.as_integral S z)) (by decide)
  rw [norm_L2_sq _ (s.as_integral S z)]
  refine (integral_mono hl (hf.integral_prod_left.const_mul (s.length * ‖s.v‖^2)) ?_).trans ?_
  · intro x
    have hx : Measurable (g x) := (source_measurable S z).comp
      (show Continuous (fun t : ℝ => x + t • s.v) by fun_prop).measurable
    have hx₁ : Integrable (g x) μ := Integrable.of_bound hx.aestronglyMeasurable (∑ i, ‖z i‖)
      (Filter.Eventually.of_forall fun _ => source_bound S z _)
    have hx₂ : Integrable (f x) μ := by
      refine Integrable.of_bound (hx.pow_const 2).aestronglyMeasurable ((∑ i, ‖z i‖)^2)
        (Filter.Eventually.of_forall fun t => ?_)
      change ‖g x t ^ 2‖ ≤ _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (source_bound S z _) _
    change ‖(∫ t, g x t ∂μ) • s.v‖^2 ≤ s.length * ‖s.v‖^2 * ∫ t, g x t ^ 2 ∂μ
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_right_comm s.length]
    exact mul_le_mul_of_nonneg_right (s.integral_sq hx₁ hx₂) (sq_nonneg _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg s.nonneg (sq_nonneg _))).trans_eq ?_
    ring

end ShapeAnalysis.FEM.Sweep
