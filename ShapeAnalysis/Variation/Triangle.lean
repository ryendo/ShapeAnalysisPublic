import ShapeAnalysis.Variation.Affine
import ShapeAnalysis.Spectrum.Triangles
import ShapeAnalysis.Numerics.FEM.Moments

/-! Two independent affine parameters fixing a horizontal base. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.Triangle
open SpecGeo FEM

private def step (A : Plane →L[ℝ] Plane) (h : ‖A‖ < 1) : Plane ≃ᴬ[ℝ] Plane :=
  let L := ContinuousLinearMap.id ℝ Plane + A
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x + A x = 0 at hx
    by_contra hn
    have hm := (A.le_opNorm x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h)
    exact hm.ne (by rw [eq_neg_of_add_eq_zero_right hx,norm_neg])
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv.toContinuousAffineEquiv

/-- Apply I+A near the origin. The fallback outside this chart is immaterial. -/
def deform (T : Triangle) (A : Plane →L[ℝ] Plane) : Triangle :=
  if h : ‖A‖ < 1 then T.transform (step A h) else T

theorem deform_vertex (T : Triangle) {A : Plane →L[ℝ] Plane} (h : ‖A‖ < 1) (i) :
    (T.deform A).points i = T.points i + A (T.points i) := by
  rw [deform,dif_pos h]
  rfl

@[simp] theorem deform_zero (T : Triangle) : T.deform 0 = T := by
  apply Affine.Simplex.ext
  intro i
  rw [deform_vertex _ (by simp)]
  simp

/-- The two components of z give the shear and the change of height. -/
def velocity : Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  LinearMap.toContinuousLinearMap {
    toFun z := (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).smulRight z
    map_add' := by intro z w; ext1 x; simp [smul_add]
    map_smul' := by intro c z; ext1 x; exact smul_comm (x 1) c z }

theorem velocity_apply (z x : Plane) : velocity z x = x 1 • z := rfl

theorem velocity_bound (z : Plane) : ‖velocity z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h := abs_real_inner_le_norm x (axis 1)
  simp [axis,EuclideanSpace.inner_single_right] at h
  rw [velocity_apply,norm_smul,mul_comm,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem velocity_axis (i : Fin 2) : ‖velocity (axis i)‖ ≤ 1 :=
  (velocity_bound _).trans (by simp [axis])

def vary (T : Triangle) (z : Plane) : Triangle := T.deform (velocity z)

@[simp] theorem vary_zero (T : Triangle) : T.vary 0 = T := by simp [vary]

theorem vary_vertex (T : Triangle) {z : Plane} (h : ‖z‖ < 1) (i) :
    (T.vary z).points i = T.points i + T.points i 1 • z :=
  T.deform_vertex ((velocity_bound z).trans_lt h) i

/-- Bounds on all ordered levels, including adjacent multiple levels. -/
theorem vary_enclosure (T : Triangle) (k : SpectralIndex) {z : Plane} {δ : ℝ}
    (hz : ‖z‖ ≤ δ) (hd : δ < 1) :
    (T.vary z).eigenvalue k ∈ Icc (T.eigenvalue k / (1+δ)^2)
      (T.eigenvalue k / (1-δ)^2) := by
  have ha := (velocity_bound z).trans hz
  let e := step (velocity z) (ha.trans_lt hd)
  have he (v : Plane) : e.toAffineEquiv.linear v = v + velocity z v := rfl
  have ha' (v : Plane) : ‖velocity z v‖ ≤ δ * ‖v‖ :=
    ((velocity z).le_opNorm v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have f (v : Plane) : ‖e.toAffineEquiv.linear v‖ ≤ (1+δ)*‖v‖ := by
    rw [he,add_mul,one_mul]
    exact (norm_add_le _ _).trans (by gcongr; exact ha' v)
  have g (v : Plane) : ‖e.symm.toAffineEquiv.linear v‖ ≤ (1-δ)⁻¹*‖v‖ := by
    rw [← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hd)]
    let w := e.symm.toAffineEquiv.linear v
    have h : w + velocity z w = v := (he w).symm.trans (e.toAffineEquiv.linear.apply_symm_apply v)
    have h' := norm_le_norm_sub_add w v
    rw [show w-v = -velocity z w by calc
      w - v = w - (w + velocity z w) := by rw [h]
      _ = _ := by abel] at h'
    rw [norm_neg] at h'
    change ‖w‖ * (1-δ) ≤ _
    linarith [ha' w]
  have hp := (norm_nonneg _).trans hz
  have b := T.affine_enclosure_on k (univ : Set Unit) (fun _ => e)
    (show T.eigenvalue k ∈ Icc (T.eigenvalue k) (T.eigenvalue k) from ⟨le_rfl,le_rfl⟩)
    (show 0 < 1+δ by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hd.le))
    (fun _ _ => f) (fun _ _ => g) (mem_univ ())
  rw [vary,deform,dif_pos (ha.trans_lt hd),div_eq_inv_mul (T.eigenvalue k) ((1-δ)^2),← inv_pow]
  exact b

def slope (T : Triangle) (k : SpectralIndex) (i : Fin 2) : ℝ :=
  fderiv ℝ (fun z => (T.vary z).eigenvalue k) 0 (axis i)

variable {T : Triangle} {k : SpectralIndex} {a b : ℝ} {u : zeroGraph T.domain}
  (iso : IsolatedLevel T.domain k a b) (hu : UnitMode T.domain k u)
include iso hu

theorem deform_expansion {κ : ℝ} (hc : RelativeGap (T.eigenvalue k) a b κ)
    {A : Plane →L[ℝ] Plane} (hr : 12*‖A‖ ≤ κ) :
    |(T.deform A).eigenvalue k - T.eigenvalue k - affineRate u A| ≤
      (8+72/κ)*T.eigenvalue k * ‖A‖^2 := by
  have ha : ‖A‖ < 1 := by linarith [hc.small]
  apply iso.affine_expansion hu hc (step A ha) _ rfl hr
  change step A ha '' T.region = (T.deform A).region
  rw [deform,dif_pos ha,region_transform]

theorem deform_derivative :
    HasFDerivAt (fun A => (T.deform A).eigenvalue k) (affineDifferential u) 0 := by
  apply iso.affine_hasFDerivAt hu
  have h : ∀ᶠ A in 𝓝 (0 : Plane →L[ℝ] Plane), ‖A‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [h] with A ha
  refine ⟨(T.deform A).domain,step A ha,?_,rfl,rfl⟩
  change step A ha '' T.region = (T.deform A).region
  rw [deform,dif_pos ha,region_transform]

theorem vary_derivative :
    HasFDerivAt (fun z => (T.vary z).eigenvalue k)
      ((affineDifferential u).comp velocity) 0 := by
  have h := deform_derivative iso hu
  rw [← velocity.map_zero] at h
  exact h.comp 0 velocity.hasFDerivAt

theorem slope_eq (i : Fin 2) : T.slope k i = affineRate u (velocity (axis i)) := by
  rw [slope,(vary_derivative iso hu).fderiv]
  rfl

end ShapeAnalysis.Triangle
