import ShapeAnalysis.Numerics.FEM.FanFlux
import ShapeAnalysis.Numerics.FEM.ReferenceMode

/-! Exact load and flux moments of the three-cell mesh. -/
noncomputable section
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
variable {Ω : EuclideanDomain 2}

theorem Tent.height_times_linear (T : Tent Ω) (he : ∀ x, T.slope x x = T.height x - 1)
    (p : Plane →L[ℝ] ℝ) :
    4 * (∫ x, p x * T.height x ∂Ω.measure) = ∫ x, p x ∂Ω.measure := by
  have hD := T.integral_limit (P := fun a => p a.1 * (a.2.1 + a.2.2 a.1))
    ((p.continuous.comp continuous_fst).mul
      (continuous_snd.fst.add (continuous_snd.snd.clm_apply continuous_fst)))
  have hV := T.integral_limit (P := fun a => p a.1 * a.2.1)
    ((p.continuous.comp continuous_fst).mul continuous_snd.fst)
  have h : (∫ x, p x * (T.height x + T.slope x x) ∂Ω.measure) =
      -2 * ∫ x, p x * T.height x ∂Ω.measure := by
    refine tendsto_nhds_unique hD ((tendsto_const_nhds.mul hV).congr' ?_)
    apply Eventually.of_forall
    intro n
    let φ := T.test n
    have hs : tsupport (fun x => p x * φ x) ⊆ Ω.carrier :=
      (closure_mono (show Function.support (fun x => p x * φ x) ⊆ Function.support φ from
        fun x hx h0 => hx (by simp [h0]))).trans φ.tsupport_subset
    have hd (x) : fderiv ℝ (fun y => p y * φ y) x x =
        p x * (φ x + fderiv ℝ φ x x) := by
      rw [show fderiv ℝ (fun y => p y * φ y) x = _ from
        (p.hasFDerivAt.mul (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp
      ring
    have ht := euler_test (Ω := Ω) (p.contDiff.mul φ.contDiff) φ.hasCompactSupport.mul_left hs
    simp_rw [hd] at ht
    exact ht.symm
  have e (x) : p x * (T.height x + T.slope x x) = 2*(p x*T.height x)-p x := by
    rw [he]; ring
  simp_rw [e] at h
  have hi : Integrable (fun x => 2*(p x*T.height x)) Ω.measure :=
    (int_cont Ω (f := fun x => p x*T.height x) (p.continuous.mul T.cont)).const_mul 2
  rw [integral_sub hi (int_cont Ω p.continuous),integral_const_mul] at h
  linarith

theorem Tent.height_times_slope (T : Tent Ω) (v : Plane) :
    (∫ x, T.slope x v * T.height x ∂Ω.measure) = 0 := by
  have ht := T.integral_limit (P := fun a => a.2.2 v * a.2.1)
    ((continuous_snd.snd.clm_apply continuous_const).mul continuous_snd.fst)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  apply Eventually.of_forall
  intro n
  let φ := T.test n
  have h := ibp_plane (Ω := Ω) v φ.contDiff φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  simp_rw [mul_comm (φ _) (fderiv ℝ φ _ v)] at h
  change 0 = ∫ x, fderiv ℝ φ x v * φ x ∂Ω.measure
  linarith

namespace Reference
open ShapeAnalysis.FEM.Frame

theorem volume_total : domain.measure.real univ = 9/2 := frame.volume_domain.trans area

theorem coord_avg (i : Fin 2) : (∫ x, x i ∂domain.measure) = 0 := by
  have h : (∫ x, side i x ∂domain.measure) = 9/2 := by
    fin_cases i
    · have hh := moment 1 0
      norm_num [Nat.factorial] at hh
      exact hh
    · have hh := moment 0 1
      norm_num [Nat.factorial] at hh
      exact hh
  have hi : Integrable (fun x : Plane => x i) domain.measure :=
    int_cont domain (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous
  unfold side at h
  rw [integral_add (integrable_const _) hi, integral_const,smul_eq_mul,volume_total] at h
  linarith

theorem coord_sq (i : Fin 2) : (∫ x, (x i)^2 ∂domain.measure) = 9/4 := by
  have h : (∫ x, side i x ^ 2 ∂domain.measure) = 27/4 := by
    fin_cases i
    · have hh := moment 2 0
      norm_num [Nat.factorial] at hh
      exact hh
    · have hh := moment 0 2
      norm_num [Nat.factorial] at hh
      exact hh
  have hc : Continuous (fun x : Plane => x i) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous
  have e (x) : side i x ^ 2 = (1+2*x i) + (x i)^2 := by unfold side; ring
  simp_rw [e] at h
  have hi := (int_cont domain hc).const_mul (2:ℝ)
  have hj : Integrable (fun x : Plane => (x i)^2) domain.measure := int_cont _ (hc.pow 2)
  rw [integral_add (f := fun x => 1+2*x i) ((integrable_const _).add hi) hj,
    integral_add (integrable_const _) hi, integral_const_mul, coord_avg,integral_const,smul_eq_mul,
    volume_total] at h
  linarith

theorem coord_flux (i : Fin 2) (r t : ℝ) :
    (∫ x : Plane, (r*x i - (frame.height x - 1/3)*t)^2 ∂domain.measure) =
      r^2*(9/4) + t^2/4 := by
  let T := frame.tent center
  let p : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have hx : (∫ x, p x ∂domain.measure) = 0 := coord_avg i
  have hy : (∫ x, p x ^ 2 ∂domain.measure) = 9/4 := coord_sq i
  have hh : (∫ x, T.height x ∂domain.measure) = 3/2 := by
    rw [T.height_integral frame.euler,volume_total]; norm_num
  have h2 : (∫ x, T.height x ^ 2 ∂domain.measure) = 3/4 := by
    rw [T.mass frame.euler,volume_total]; norm_num
  have hz : (∫ x, p x * T.height x ∂domain.measure) = 0 := by
    linarith only [T.height_times_linear frame.euler p, hx]
  have hp := int_cont domain p.continuous
  have ht := int_cont domain T.cont
  have hu : Integrable (fun x => p x ^ 2) domain.measure := int_cont _ (p.continuous.pow 2)
  have hv : Integrable (fun x => T.height x ^ 2) domain.measure := int_cont _ (T.cont.pow 2)
  have hw : Integrable (fun x => p x * T.height x) domain.measure :=
    int_cont _ (p.continuous.mul T.cont)
  have he (x : Plane) : (r*x i - (frame.height x - 1/3)*t)^2 =
      r^2*(p x)^2 + t^2*T.height x^2 + (-2*r*t)*(p x*T.height x) +
      (2*r*t/3)*p x + (-2*t^2/3)*T.height x + t^2/9 := by
    change (r*p x - (T.height x - 1/3)*t)^2 = _
    ring
  simp_rw [he]
  have hA : Integrable (fun x => r^2*(p x)^2 + t^2*T.height x^2) domain.measure :=
    (hu.const_mul _).add (hv.const_mul _)
  have hB : Integrable (fun x => r^2*(p x)^2 + t^2*T.height x^2 +
      (-2*r*t)*(p x*T.height x)) domain.measure := hA.add (hw.const_mul _)
  have hC : Integrable (fun x => r^2*(p x)^2 + t^2*T.height x^2 +
      (-2*r*t)*(p x*T.height x) + (2*r*t/3)*p x) domain.measure := hB.add (hp.const_mul _)
  have hD : Integrable (fun x => r^2*(p x)^2 + t^2*T.height x^2 +
      (-2*r*t)*(p x*T.height x) + (2*r*t/3)*p x + (-2*t^2/3)*T.height x) domain.measure :=
    hC.add (ht.const_mul _)
  rw [integral_add hD (integrable_const _),integral_add hC (ht.const_mul _),
    integral_add hB (hp.const_mul _),integral_add hA (hw.const_mul _),
    integral_add (hu.const_mul _) (hv.const_mul _)]
  simp only [integral_const_mul, hx, hy, hh, h2, hz, integral_const, smul_eq_mul, volume_total]
  ring

theorem flux_norm_sq (z : CellData) :
    ‖frame.flux z‖^2 = 9/8 * mean z ^ 2 +
      ((frame.offset z 0)^2 + (frame.offset z 1)^2)/4 := by
  rw [norm_L2_sq _ (frame.flux_ae z)]
  have hi (i : Fin 2) : Integrable (fun x => (frame.fluxFn z x i)^2) domain.measure :=
    int_cont _ ((((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous).comp
      (frame.flux_cont z)).pow 2)
  have he (x : Plane) : ‖frame.fluxFn z x‖^2 =
      (frame.fluxFn z x 0)^2 + (frame.fluxFn z x 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
  simp_rw [he]
  rw [integral_add (hi 0) (hi 1)]
  have h (i : Fin 2) : (∫ x, (frame.fluxFn z x i)^2 ∂domain.measure) =
      (-mean z/2)^2*(9/4) + (frame.offset z i)^2/4 := coord_flux i _ _
  rw [h,h]
  ring

end Reference
end ShapeAnalysis.FEM
