import TriangleSimplicity.EdgeLimit
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

theorem Limit.mem {F f} (h : Limit F f) (Ω : EuclideanDomain 2) :
    MemLp f 2 Ω.measure := by
  obtain ⟨C,hc⟩ := h.bound
  apply MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h.cont n).aestronglyMeasurable) (Eventually.of_forall h.conv)) C
  exact Eventually.of_forall fun x => le_of_tendsto (h.conv x).norm
    (Eventually.of_forall fun n => hc n x)

theorem Limit.times {F f} (h : Limit F f) (Ω : EuclideanDomain 2) {g : Plane → ℝ}
    (hg : Continuous g) : Integrable (fun x => f x * g x) Ω.measure := by
  obtain ⟨C,hC⟩ := Ω.isBounded_carrier.isCompact_closure.exists_bound_of_continuousOn
    hg.continuousOn
  exact ((h.mem Ω).integrable (by norm_num)).mul_bdd hg.aestronglyMeasurable
    ((ae_inside Ω).mono fun x hx => hC x (subset_closure hx))

theorem Limit.vector {F f} (h : Limit F f) (Ω : EuclideanDomain 2) (a : Plane) :
    MemLp (fun x => f x • a) 2 Ω.measure := by
  obtain ⟨C,hc⟩ := h.bound
  apply MemLp.of_bound ((h.mem Ω).aestronglyMeasurable.smul aestronglyMeasurable_const)
    (C * ‖a‖)
  refine Eventually.of_forall fun x => ?_
  change ‖f x • a‖ ≤ C * ‖a‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (le_of_tendsto (h.conv x).norm
    (Eventually.of_forall fun n => hc n x)) (norm_nonneg _)

def field (R S : Roof) (a b x : Plane) : Plane :=
  (R.hat x * S.diff x b) • a - (R.hat x * S.diff x a) • b

def source (R S : Roof) (a b x : Plane) : ℝ :=
  R.diff x b * S.diff x a - R.diff x a * S.diff x b

/-- A rotated gradient times a hat. No boundary trace is imposed on either factor. -/
theorem weak (R S : Roof) (hR : ∀ x, R.f x ≤ 1) (a b : Plane) (Ω : EuclideanDomain 2) :
    ∃ (v : EuclideanGradL2 Ω) (u : EuclideanL2 Ω),
      ⇑v =ᵐ[Ω.measure] field R S a b ∧ ⇑u =ᵐ[Ω.measure] source R S a b ∧
      ∀ w, inner ℝ v (gradZero Ω w) = inner ℝ u (valueZero Ω w) := by
  have p (i) := (hat_limit R hR).mul (slope_limit S i)
  have q (i j) := (slope_limit R i).mul (slope_limit S j)
  have hv : MemLp (field R S a b) 2 Ω.measure :=
    ((p b).vector Ω a).sub ((p a).vector Ω b)
  have hu : MemLp (source R S a b) 2 Ω.measure :=
    ((q b a).mem Ω).sub ((q a b).mem Ω)
  let v := hv.toLp _
  let u := hu.toLp _
  have ev : ⇑v =ᵐ[Ω.measure] field R S a b := hv.coeFn_toLp
  have eu : ⇑u =ᵐ[Ω.measure] source R S a b := hu.coeFn_toLp
  refine ⟨v,u,ev,eu,fun w => ?_⟩
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun z => inner ℝ v (gradZero Ω z) = inner ℝ u (valueZero Ω z)) w ?_ ?_
  · exact isClosed_eq (continuous_const.inner (gradZero Ω).continuous)
      (continuous_const.inner (valueZero Ω).continuous)
  intro φ
  change inner ℝ v (gradTest Ω φ) = inner ℝ u (valTest Ω φ)
  rw [L2.inner_def,L2.inner_def]
  have h := balance R S hR a b φ
  rw [← integral_sub ((p b).times Ω (smooth_der φ.contDiff a).continuous)
        ((p a).times Ω (smooth_der φ.contDiff b).continuous),
      ← integral_sub ((q b a).times Ω φ.contDiff.continuous)
        ((q a b).times Ω φ.contDiff.continuous)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ev,Tent.grad_ae φ] with x hx hy
    rw [hx,hy,real_inner_comm,InnerProductSpace.toDual_symm_apply,field,map_sub,map_smul,map_smul]
    rfl
  apply integral_congr_ae
  filter_upwards [eu,valTest_ae Ω φ] with x hx hy
  rw [hx,hy,Real.inner_apply,source,sub_mul]

end TriangleSimplicity.Edge
