import ShapeAnalysis.Analysis.ConformingHat

/-! Integral identities for the value and slope of planar piecewise linear tents. -/
noncomputable section
open Set Filter Topology MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
variable {Ω : EuclideanDomain 2}

abbrev Data := Plane × ℝ × (Plane →L[ℝ] ℝ)

def sample (φ : Plane → ℝ) (x : Plane) : Data := (x, φ x, fderiv ℝ φ x)

def Tent.data (T : Tent Ω) (x : Plane) : Data := (x, T.height x, T.slope x)

theorem Tent.integral_limit (T : Tent Ω) {P : Data → ℝ} (hp : Continuous P) :
    Tendsto (fun n => ∫ x, P (sample (T.test n) x) ∂Ω.measure) atTop
      (𝓝 (∫ x, P (T.data x) ∂Ω.measure)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp Ω.isBounded_carrier
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Plane) R).prod
    ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : Plane →L[ℝ] ℝ)
      (profile_bound.choose * T.approx.C)))).exists_bound_of_continuousOn hp.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · intro n
    have hc : Continuous (sample (T.test n)) :=
      continuous_id.prodMk ((T.test n).contDiff.continuous.prodMk
        ((T.test n).contDiff.continuous_fderiv (by simp)))
    exact (hp.comp hc).aestronglyMeasurable
  · intro n
    filter_upwards [ae_inside Ω] with x hx
    refine hC _ ⟨hR hx, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact T.test_bound n hx
    · rw [Metric.mem_closedBall, dist_zero_right]; exact T.approx.cut_grad_bound n x
  · filter_upwards [ae_inside Ω] with x hx
    obtain ⟨hv,hg⟩ := T.approx.cut_limit x ((T.inside x).mp hx)
    exact hp.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
      (hv.prodMk_nhds (tendsto_const_nhds.congr' (hg.mono fun n hn => hn.symm))))

/-- A test function and its derivative vanish off the open domain. -/
private theorem transfer {f : Plane → ℝ} (hf : tsupport f ⊆ Ω.carrier) :
    (∫ x, f x ∂Ω.measure) = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun ht => hx (hf ht)

theorem ibp_plane {f g : Plane → ℝ} (v : Plane) (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω.carrier) :
    (∫ x, g x * fderiv ℝ f x v ∂Ω.measure) =
      -(∫ x, fderiv ℝ g x v * f x ∂Ω.measure) := by
  have hfg : tsupport (fun x => g x * fderiv ℝ f x v) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ f)
      (fun ht => hn (tsupport_fderiv_subset ℝ ht)), zero_apply, mul_zero]
  have hgf (q : Plane → ℝ) : tsupport (fun x => q x * f x) ⊆ tsupport f :=
    closure_mono fun x hx h0 => hx (by simp [h0])
  rw [transfer (hfg.trans hs), transfer ((hgf _).trans hs)]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hg.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hfg)
  · exact (hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hg.differentiable (by simp) x
  · exact fun x _ => hf.differentiable (by simp) x

def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

theorem split (x : Plane) : x = x 0 • axis 0 + x 1 • axis 1 := by
  ext i
  fin_cases i <;> simp [axis]

theorem int_cont (Ω : EuclideanDomain 2) {f : Plane → ℝ} (h : Continuous f) :
    Integrable f Ω.measure :=
  (h.continuousOn.integrableOn_compact Ω.isBounded_carrier.isCompact_closure).mono_set subset_closure

theorem euler_test {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω.carrier) :
    (∫ x, fderiv ℝ f x x ∂Ω.measure) = -2 * ∫ x, f x ∂Ω.measure := by
  let p (i : Fin 2) := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)
  have h (i : Fin 2) : (∫ x, p i x * fderiv ℝ f x (axis i) ∂Ω.measure) =
      -(∫ x, f x ∂Ω.measure) := by
    rw [ibp_plane (axis i) (p i).contDiff hf hc hs]
    simp only [ContinuousLinearMap.fderiv]
    simp [p, axis]
  have hi (i) : Integrable (fun x => p i x * fderiv ℝ f x (axis i)) Ω.measure :=
    int_cont Ω ((p i).continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
  have he (x : Plane) : fderiv ℝ f x x =
      p 0 x * fderiv ℝ f x (axis 0) + p 1 x * fderiv ℝ f x (axis 1) := by
    conv_lhs => arg 2; rw [split x]
    rw [map_add, map_smul, map_smul]
    rfl
  simp_rw [he]
  rw [integral_add (hi 0) (hi 1), h, h]
  ring

namespace Tent
variable (T : Tent Ω)

theorem slope_integral (v : Plane) : (∫ x, T.slope x v ∂Ω.measure) = 0 := by
  have ht := T.integral_limit (P := fun p => p.2.2 v)
    (continuous_snd.snd.clm_apply continuous_const)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  apply Eventually.of_forall
  intro n
  simpa [sample] using (ibp_plane (Ω := Ω) (g := fun _ => 1) v contDiff_const
    (T.test n).contDiff (T.test n).hasCompactSupport (T.test n).tsupport_subset).symm

theorem height_integral (he : ∀ x, T.slope x x = T.height x - 1) :
    (∫ x, T.height x ∂Ω.measure) = Ω.measure.real univ / 3 := by
  have hD := T.integral_limit (P := fun p => p.2.2 p.1)
    (continuous_snd.snd.clm_apply continuous_fst)
  have hV := T.integral_limit (P := fun p => p.2.1) continuous_snd.fst
  have h : (∫ x, T.slope x x ∂Ω.measure) = -2 * ∫ x, T.height x ∂Ω.measure :=
    tendsto_nhds_unique hD ((tendsto_const_nhds.mul hV).congr' (Eventually.of_forall fun n =>
      (euler_test (Ω := Ω) (T.test n).contDiff (T.test n).hasCompactSupport
        (T.test n).tsupport_subset).symm))
  simp_rw [he] at h
  rw [integral_sub (int_cont Ω T.cont) (integrable_const _), integral_const, smul_eq_mul] at h
  linarith

theorem mass (he : ∀ x, T.slope x x = T.height x - 1) :
    (∫ x, T.height x ^ 2 ∂Ω.measure) = Ω.measure.real univ / 6 := by
  have hD := T.integral_limit (P := fun p => 2 * p.2.1 * p.2.2 p.1)
    ((continuous_const.mul continuous_snd.fst).mul (continuous_snd.snd.clm_apply continuous_fst))
  have hV := T.integral_limit (P := fun p => p.2.1 ^ 2) (continuous_snd.fst.pow 2)
  have h : (∫ x, 2 * T.height x * T.slope x x ∂Ω.measure) =
      -2 * ∫ x, T.height x ^ 2 ∂Ω.measure := by
    refine tendsto_nhds_unique hD ((tendsto_const_nhds.mul hV).congr' ?_)
    apply Eventually.of_forall
    intro n
    let φ := T.test n
    have hs : tsupport (fun x => φ x ^ 2) ⊆ Ω.carrier :=
      (closure_mono (show Function.support (fun x => φ x ^ 2) ⊆ Function.support φ from
        fun x hx h0 => hx (by simp [h0]))).trans φ.tsupport_subset
    have hφ (x) : fderiv ℝ (fun y => φ y ^ 2) x x = 2 * φ x * fderiv ℝ φ x x := by
      rw [(((φ.contDiff.differentiable (by simp) x).hasFDerivAt).pow 2).fderiv]
      simp
    have hh := euler_test (Ω := Ω) (φ.contDiff.pow 2) (φ.hasCompactSupport.comp_left
      (g := fun r : ℝ => r^2) (by simp)) hs
    simp_rw [hφ] at hh
    exact hh.symm
  have eq (x) : 2 * T.height x * T.slope x x = 2 * (T.height x ^ 2 - T.height x) := by
    rw [he]; ring
  simp_rw [eq] at h
  rw [integral_const_mul, integral_sub (int_cont Ω (f := fun x => T.height x ^ 2) (T.cont.pow 2)) (int_cont Ω T.cont),
    T.height_integral he] at h
  linarith

/-- Three prescribed slopes can lie on a common circle in the dual plane.
The linear term integrates to zero, leaving an exact energy per unit area. -/
theorem energy {c : ℝ} {v : Plane} (h : ∀ x, ‖T.slope x‖^2 = c + T.slope x v) :
    (∫ x, ‖T.slope x‖^2 ∂Ω.measure) = c * Ω.measure.real univ := by
  have hS : Integrable (fun x => T.slope x v) Ω.measure := by
    obtain ⟨u, _, hg⟩ := T.realization
    refine ((Lp.memLp (component Ω v (gradZero Ω u))).integrable (by norm_num)).congr ?_
    filter_upwards [component_ae Ω v (gradZero Ω u), hg] with x hx he
    rw [hx, he, gradient, InnerProductSpace.toDual_symm_apply]
  simp_rw [h]
  rw [integral_add (integrable_const _) hS, T.slope_integral, integral_const, smul_eq_mul]
  ring

end Tent
end ShapeAnalysis.FEM
