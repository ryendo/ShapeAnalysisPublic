import ShapeAnalysis.Numerics.FEM.CellLoads

/-! Integration along a fixed ray gives an equilibrated flux for every cell
load. No alignment between the partition and the ray direction is required. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM

/-- The translated domain is disjoint in the chosen direction. -/
structure Sweep (Ω : EuclideanDomain 2) where
  v : Plane
  length : ℝ
  nonneg : 0 ≤ length
  exits (x) : x ∈ (Ω.carrier : Set Plane) → x - length • v ∉ (Ω.carrier : Set Plane)

namespace Sweep
variable {Ω : EuclideanDomain 2} (s : Sweep Ω) {U : Set Plane}

def hit (U : Set Plane) := (U ∩ (Ω.carrier : Set Plane)).indicator (fun _ => (1:ℝ))

def coeff (U : Set Plane) (x : Plane) :=
  ∫ t in Ioc 0 s.length, hit (Ω := Ω) U (x+t • s.v)

theorem hit_bound (U : Set Plane) (x : Plane) : ‖hit (Ω := Ω) U x‖ ≤ 1 := by
  simp only [hit,indicator]
  split <;> simp

theorem coeff_bound (U : Set Plane) (x : Plane) : ‖s.coeff U x‖ ≤ s.length := by
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t =>
    hit_bound (Ω := Ω) U (x+t • s.v))).trans ?_
  rw [one_mul,measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
    Real.volume_real_Ioc,sub_zero,max_eq_left s.nonneg]

theorem coeff_strong (hu : MeasurableSet U) : StronglyMeasurable (s.coeff U) := by
  have hm : Measurable (hit (Ω := Ω) U) :=
    measurable_const.indicator (hu.inter Ω.carrier.isOpen.measurableSet)
  have h : StronglyMeasurable (Function.uncurry fun (x : Plane) (t : ℝ) =>
      hit (Ω := Ω) U (x+t • s.v)) :=
    (hm.comp (show Continuous (fun z : Plane × ℝ => z.1 + z.2 • s.v) by fun_prop).measurable).stronglyMeasurable
  exact h.integral_prod_right

theorem mem (hu : MeasurableSet U) :
    MemLp (fun x => s.coeff U x • s.v) 2 Ω.measure := by
  refine MemLp.of_bound ((s.coeff_strong hu).smul stronglyMeasurable_const).aestronglyMeasurable
    (s.length * ‖s.v‖) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (s.coeff_bound U x) (norm_nonneg _)

def column (hu : MeasurableSet U) : EuclideanGradL2 Ω := (s.mem hu).toLp _

theorem column_ae (hu : MeasurableSet U) :
    ⇑(s.column hu) =ᵐ[Ω.measure] fun x => s.coeff U x • s.v :=
  MemLp.coeFn_toLp (s.mem hu)

private theorem fundamental (φ : Test Ω) (x) (hx : x ∈ (Ω.carrier : Set Plane)) :
    (∫ t in Ioc 0 s.length, fderiv ℝ φ (x-t • s.v) s.v) = φ x := by
  let p := fun t : ℝ => x - t • s.v
  have hp (t) : HasDerivAt p (-s.v) t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const s.v).const_sub x
  have he (t) : HasDerivAt (φ ∘ p) (-fderiv ℝ φ (p t) s.v) t := by
    simpa only [map_neg] using
      (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hp t)
  have hi : Continuous (fun t => -fderiv ℝ φ (p t) s.v) :=
    (((φ.contDiff.continuous_fderiv (by simp)).comp
      (show Continuous p by unfold p; fun_prop)).clm_apply continuous_const).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => he t) (hi.intervalIntegrable (0:ℝ) s.length)
  have hz : φ (x - s.length • s.v) = 0 := image_eq_zero_of_notMem_tsupport
    fun hh => s.exits x hx (φ.tsupport_subset hh)
  rw [intervalIntegral.integral_of_le s.nonneg,integral_neg] at h
  simpa [p,hz] using h

private theorem translated (U : Set Plane) (φ : Test Ω) (t : ℝ) :
    (∫ x, hit (Ω := Ω) U (x+t • s.v) * fderiv ℝ φ x s.v ∂Ω.measure) =
      ∫ y, hit (Ω := Ω) U y * fderiv ℝ φ (y-t • s.v) s.v ∂Ω.measure := by
  let g := fun y => hit (Ω := Ω) U y * fderiv ℝ φ (y-t • s.v) s.v
  have he (x) : hit (Ω := Ω) U (x+t • s.v) * fderiv ℝ φ x s.v = g (x+t • s.v) := by simp [g]
  have hs : (∫ x, g (x+t • s.v) ∂Ω.measure) = ∫ x, g (x+t • s.v) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [← he, image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
      (fun h => hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))),zero_apply,mul_zero]
  have ht : (∫ x, g x ∂Ω.measure) = ∫ x, g x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    simp [g,hit,indicator,hx]
  simp_rw [he]
  exact hs.trans ((integral_add_right_eq_self g _).trans ht.symm)

theorem test_balance (hu : MeasurableSet U) (φ : Test Ω) :
    inner ℝ (s.column hu) (gradTest Ω φ) =
      inner ℝ (indicatorConstLp 2 hu (measure_ne_top Ω.measure _) (1:ℝ)) (valTest Ω φ) := by
  let d := fun x => fderiv ℝ φ x s.v
  let A := Ioc 0 s.length
  let P := Ω.measure.prod (volume.restrict A)
  let a := fun (x : Plane) (t : ℝ) => hit (Ω := Ω) U (x+t • s.v) * d x
  let b := fun (x : Plane) (t : ℝ) => hit (Ω := Ω) U x * d (x-t • s.v)
  have hd : Continuous d := (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hm : Measurable (hit (Ω := Ω) U) :=
    measurable_const.indicator (hu.inter Ω.carrier.isOpen.measurableSet)
  have hprod {p q : Plane × ℝ → Plane} (hp : Continuous p) (hq : Continuous q) :
      Integrable (fun z => hit (Ω := Ω) U (p z) * d (q z)) P := by
    have hK := Ω.isBounded_carrier.isCompact_closure.prod (isCompact_Icc (a := 0) (b := s.length))
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hd.comp hq).continuousOn
    refine Integrable.of_bound
      (((hm.comp hp.measurable).mul (hd.comp hq).measurable).aestronglyMeasurable) C ?_
    unfold P EuclideanDomain.measure
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (Ω.carrier.isOpen.measurableSet.prod
      (show MeasurableSet A from measurableSet_Ioc))] with z hz
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hit_bound _ _)).trans
      (hC z ⟨subset_closure hz.1,Ioc_subset_Icc_self hz.2⟩)
  have ha : Integrable (Function.uncurry a) P :=
    hprod (p := fun z => z.1 + z.2 • s.v) (q := Prod.fst) (by fun_prop) continuous_fst
  have hb : Integrable (Function.uncurry b) P :=
    hprod (p := Prod.fst) (q := fun z => z.1 - z.2 • s.v) continuous_fst (by fun_prop)
  rw [L2.inner_def,L2.inner_def]
  trans ∫ x, ∫ t in A, a x t ∂volume ∂Ω.measure
  · apply integral_congr_ae
    filter_upwards [s.column_ae hu,gradTest_ae Ω φ s.v] with x hx hy
    rw [hx,real_inner_smul_left,real_inner_comm,hy]
    exact (integral_mul_const _ _).symm
  trans ∫ x, ∫ t in A, b x t ∂volume ∂Ω.measure
  · rw [integral_integral_swap ha,integral_integral_swap hb]
    exact integral_congr_ae (Filter.Eventually.of_forall (s.translated U φ))
  apply integral_congr_ae
  filter_upwards [ae_inside Ω, valTest_ae Ω φ,
    (indicatorConstLp_coeFn (p := 2) (hs := hu) (hμs := measure_ne_top Ω.measure _) (c := (1:ℝ)))]
    with x hx hy hz
  unfold b d A
  rw [integral_const_mul,s.fundamental φ x hx,hy,hz,Real.inner_apply]
  unfold hit
  by_cases h : x ∈ U
  · rw [indicator_of_mem (show x ∈ U ∩ (Ω.carrier : Set Plane) from ⟨h,hx⟩),indicator_of_mem h]
  · rw [indicator_of_notMem (show x ∉ U ∩ (Ω.carrier : Set Plane) from fun k => h k.1),
      indicator_of_notMem h]

theorem balance (hu : MeasurableSet U) (w : zeroGraph Ω) :
    inner ℝ (s.column hu) (gradZero Ω w) =
      inner ℝ (indicatorConstLp 2 hu (measure_ne_top Ω.measure _) (1:ℝ)) (valueZero Ω w) := by
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun u => inner ℝ (s.column hu) (gradZero Ω u) =
      inner ℝ (indicatorConstLp 2 hu (measure_ne_top Ω.measure _) (1:ℝ)) (valueZero Ω u))
    w ?_ (s.test_balance hu)
  exact isClosed_eq (continuous_const.inner (gradZero Ω).continuous)
    (continuous_const.inner (valueZero Ω).continuous)

variable {m : ℕ} (S : Cells Ω m)

def flux : (Fin m → ℝ) →ₗ[ℝ] EuclideanGradL2 Ω :=
  ∑ i, (LinearMap.toSpanSingleton ℝ _
    (s.column (S.cell i).carrier.isOpen.measurableSet)).comp (LinearMap.proj i)

theorem flux_balance (z : Fin m → ℝ) (w : zeroGraph Ω) :
    inner ℝ (s.flux S z) (gradZero Ω w) = inner ℝ (S.load z) (valueZero Ω w) := by
  rw [flux,LinearMap.sum_apply,S.load_apply,sum_inner,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply,LinearMap.toSpanSingleton_apply,LinearMap.proj_apply,
    real_inner_smul_left,real_inner_smul_left,s.balance]
  rfl

end Sweep
end ShapeAnalysis.FEM
