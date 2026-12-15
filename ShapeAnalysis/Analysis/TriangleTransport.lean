import ShapeAnalysis.Analysis.AffineHessian

/-! Transport of smooth elliptic loads from the reference triangle. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Chart

private def fromReference (F : Frame) : Plane →ᵃ[ℝ] Plane where
  toFun z := ((z 0 + 1)/3) • (F.vertex 0 - F.vertex 2) +
    ((z 1 + 1)/3) • (F.vertex 1 - F.vertex 2) + F.vertex 2
  linear := (1/3:ℝ) •
    (((EuclideanSpace.proj 0).toLinearMap.smulRight (F.vertex 0 - F.vertex 2)) +
    ((EuclideanSpace.proj 1).toLinearMap.smulRight (F.vertex 1 - F.vertex 2)))
  map_vadd' p v := by ext k; simp; ring

private theorem bijective (F : Frame) : Function.Bijective (fromReference F) := by
  have hs : Function.Surjective (fromReference F) := by
    intro x
    refine ⟨point (3 * F.weight 0 x - 1) (3 * F.weight 1 x - 1),?_⟩
    have h := F.reconstruct x
    have he := F.total x
    rw [Fin.sum_univ_three] at h he
    rw [show F.weight 2 x = 1 - F.weight 0 x - F.weight 1 x by linarith] at h
    exact Eq.trans (by ext k; simp [fromReference]; ring) h
  exact ⟨(fromReference F).linear_injective_iff.mp (LinearMap.injective_iff_surjective.mpr
    ((fromReference F).linear_surjective_iff.mpr hs)),hs⟩

theorem exists_chart (F : Frame) :
    ∃ e : Plane ≃ᴬ[ℝ] Plane, e ⁻¹' (domain.carrier : Set Plane) = ((Triangle.domain F.triangle).carrier : Set Plane) := by
  let b := AffineEquiv.toContinuousAffineEquiv (AffineEquiv.ofBijective (bijective F))
  have he : frame.triangle.transform b = F.triangle := by
    apply Affine.Simplex.ext
    intro i
    change fromReference F (frame.vertex i) = F.vertex i
    fin_cases i <;> norm_num [fromReference,frame,point]
    rfl
  refine ⟨b.symm,?_⟩
  change b.symm ⁻¹' frame.triangle.region = F.triangle.region
  rw [← he,Triangle.region_transform]
  ext x
  exact ⟨fun h => ⟨b.symm x,h,b.apply_symm_apply x⟩,by
    rintro ⟨y,hy,rfl⟩
    simpa only [mem_preimage,ContinuousAffineEquiv.symm_apply_apply] using hy⟩

variable {Ω : EuclideanDomain 2} (e : Plane ≃ᴬ[ℝ] Plane)
  (he : e ⁻¹' (domain.carrier : Set Plane) = (Ω.carrier : Set Plane))
include he

theorem integral_comp (g : Plane → ℝ) :
    (∫ x, g (e x) ∂Ω.measure) = SpecGeo.Pullback.jac e * ∫ y, g y ∂domain.measure := by
  have h := SpecGeo.Pullback.change_variables e ((domain.carrier : Set Plane).indicator g)
  rw [integral_indicator domain.carrier.isOpen.measurableSet] at h
  refine Eq.trans ?_ h
  change (∫ x in (Ω.carrier : Set Plane), (g ∘ e) x) = _
  rw [← integral_indicator Ω.carrier.isOpen.measurableSet,← he]
  simp only [indicator_comp_right]

theorem hdet_zero_comp {f : Plane → ℝ} (hf : Core f) :
    (∫ x, hdet (f ∘ e) x ∂Ω.measure) = 0 := by
  simp_rw [hdet_comp e hf.smooth]
  rw [integral_const_mul,integral_comp e he,hdet_zero hf.smooth hf.walls,mul_zero,mul_zero]

theorem transport_dense (A : Form) (hd : A.Definite) :
    Dense (A.loads Ω e : Set (EuclideanL2 Ω)) := by
  apply dense_loads_of_total
  intro w hw
  apply valTest_total Ω
  intro φ
  obtain ⟨v,hv⟩ := continuous_load domain (φ.contDiff.continuous.comp e.symm.continuous)
  let y := valTest Ω φ
  let S := {h : EuclideanL2 domain | (inner ℝ w y)^2 ≤
    ‖w‖^2 * (SpecGeo.Pullback.jac e * ‖v-h‖^2)}
  have hs : IsClosed S := by unfold S; apply isClosed_le <;> fun_prop
  have hi : (A.loads domain id : Set (EuclideanL2 domain)) ⊆ S := by
    rintro h ⟨f,hf,hh⟩
    obtain ⟨g,hg⟩ := continuous_load Ω ((A.continuous hf).comp e.continuous)
    have hz := hw g ⟨f,hf,hg⟩
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (y-g)) 2
    rw [sq_abs,inner_sub_right,hz,sub_zero,mul_pow] at H
    let r := fun x => φ (e.symm x) - A.apply f x
    have hu : ⇑(v-h) =ᵐ[domain.measure] r := by
      filter_upwards [Lp.coeFn_sub v h,hv,hh] with x hx ha hb
      rw [hx,Pi.sub_apply,ha,hb]
      rfl
    have hu' : ⇑(y-g) =ᵐ[Ω.measure] r ∘ e := by
      filter_upwards [Lp.coeFn_sub y g,valTest_ae Ω φ,hg] with x hx ha hb
      rw [hx,Pi.sub_apply,show y x = φ x from ha,hb]
      simp [r]
    have hn : ‖y-g‖^2 = SpecGeo.Pullback.jac e * ‖v-h‖^2 := by
      rw [load_norm hu',load_norm hu]
      exact integral_comp e he (fun x => r x ^ 2)
    rw [hn] at H
    exact H
  have h : v ∈ S := closure_minimal hi hs (A.dense hd v)
  change (inner ℝ w y)^2 ≤ ‖w‖^2 * (SpecGeo.Pullback.jac e * ‖v-v‖^2) at h
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

end ShapeAnalysis.FEM.Reference.Chart
