import TriangleSimplicity.Spectrum
import ShapeAnalysis.Numerics.FEM.Flux
import ShapeAnalysis.Numerics.FEM.P1Bounds
import ShapeAnalysis.Analysis.CellAverage
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
open ShapeAnalysis ShapeAnalysis.FEM ShapeAnalysis.Triangle
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.First

/-! A local logarithmic estimate derived from the first variational level.
The regularized Euclidean norm stays in the smooth test class. -/
variable {Ω : EuclideanDomain 2}

def total (f : Test Ω) := ∫ x, (f x)^2 ∂Ω.measure
def dir (f : Test Ω) := ∫ x, ‖fderiv ℝ f x‖^2 ∂Ω.measure

theorem total_eq (f : Test Ω) : total f = ‖valTest Ω f‖^2 := by
  rw [norm_L2_sq _ (valTest_ae Ω f)]
  simp [total,Real.norm_eq_abs]

theorem dir_eq (f : Test Ω) : dir f = ‖gradTest Ω f‖^2 := by
  rw [norm_L2_sq _ (Tent.grad_ae f)]
  simp [dir]

theorem least (f : Test Ω) : SpecGeo.level Ω 1 * total f ≤ dir f := by
  rw [total_eq,dir_eq]
  by_cases hz : valTest Ω f = 0
  · rw [hz,norm_zero,zero_pow (by decide),mul_zero]; exact sq_nonneg _
  have hp := norm_pos_iff.mpr hz
  let x := SpecGeo.Pullback.trialMap Ω f
  have hx : ‖valueZero Ω x‖ = ‖valTest Ω f‖ := rfl
  have hv : ‖valueZero Ω (‖valTest Ω f‖⁻¹ • x)‖ = 1 := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),hx,inv_mul_cancel₀ hp.ne']
  have h := SpecGeo.level_one_le _ hv
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_pow,inv_pow,
    ← div_eq_inv_mul,le_div_iff₀ (by positivity)] at h
  exact h

private def roll (f g : Test Ω) (ε : ℝ) (he : 0 < ε) : Test Ω where
  toFun x := √(f x ^ 2 + g x ^ 2 + ε^2) - ε
  contDiff' := ((((f.contDiff.pow 2).add (g.contDiff.pow 2)).add contDiff_const).sqrt
    (fun x => (by positivity : 0 < f x ^ 2 + g x ^ 2 + ε^2).ne')).sub contDiff_const
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (IsCompact.union f.hasCompactSupport g.hasCompactSupport)
    intro x hx
    by_contra! h
    rw [Set.mem_union,not_or] at h
    apply hx
    simp [image_eq_zero_of_notMem_tsupport h.1,image_eq_zero_of_notMem_tsupport h.2,he.le]
  tsupport_subset' := by
    apply closure_minimal _ (isClosed_tsupport f |>.union (isClosed_tsupport g)) |>.trans
      (union_subset f.tsupport_subset g.tsupport_subset)
    intro x hx
    by_contra! h
    rw [Set.mem_union,not_or] at h
    apply hx
    simp [image_eq_zero_of_notMem_tsupport h.1,image_eq_zero_of_notMem_tsupport h.2,he.le]

private theorem roll_mass (f g : Test Ω) {ε : ℝ} (he : 0 < ε) :
    total f ≤ (1+ε)*total (roll f g ε he) + Ω.measure.real univ * ε := by
  let w := roll f g ε he
  have h (x : Plane) : f x^2 ≤ (1+ε)*w x^2 + ε := by
    have e : (w x+ε)^2 = f x^2 + g x^2 + ε^2 := by
      change (√(f x ^ 2 + g x ^ 2 + ε^2) - ε + ε)^2 = _
      rw [sub_add_cancel,Real.sq_sqrt (by positivity)]
    linarith only [e,sq_nonneg (g x),mul_nonneg he.le (sq_nonneg (w x-1))]
  have H := integral_mono (int_cont Ω (f.contDiff.continuous.pow 2))
    (((int_cont Ω (w.contDiff.continuous.pow 2)).const_mul (1+ε)).add (integrable_const ε)) h
  erw [integral_add ((int_cont Ω (w.contDiff.continuous.pow 2)).const_mul (1+ε))
    (integrable_const ε),integral_const_mul,integral_const,smul_eq_mul] at H
  exact H

private theorem coordRoll (f g : Test Ω) {ε : ℝ} (he : 0 < ε) (x v : Plane) :
    fderiv ℝ (roll f g ε he) x v =
      (f x * fderiv ℝ f x v + g x * fderiv ℝ g x v) / √(f x^2+g x^2+ε^2) := by
  have hf := (f.contDiff.differentiable (by simp) x).hasFDerivAt
  have hg := (g.contDiff.differentiable (by simp) x).hasFDerivAt
  have ht := (((((hf.pow 2).add (hg.pow 2)).add_const (ε^2)).sqrt
    (show f x^2+g x^2+ε^2 ≠ 0 by positivity)).sub_const ε)
  change fderiv ℝ (fun y => √(f y^2+g y^2+ε^2)-ε) x v = _
  simp only [Pi.add_apply] at ht
  rw [ht.fderiv]
  simp [div_eq_mul_inv]; ring

private theorem basic (a b p q ε : ℝ) (he : 0 < ε) :
    ((a*p+b*q)/√(a^2+b^2+ε^2))^2 ≤ p^2+q^2 := by
  rw [div_pow,Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (a*q-b*p),sq_nonneg (p*ε),sq_nonneg (q*ε)]

private theorem gain (a p ε : ℝ) :
    (a*p/√(a^2+1^2+ε^2))^2 + ((√(1+a^2))⁻¹*p)^2 ≤ p^2 := by
  rw [div_pow,Real.sq_sqrt (by positivity),mul_pow (√(1+a^2))⁻¹,inv_pow,
    Real.sq_sqrt (by positivity),← div_eq_inv_mul]
  field_simp
  linarith only [sq_nonneg (a*p*ε)]

def logDir (f : Test Ω) (x : Plane) := ‖fderiv ℝ (fun y => arsinh (f y)) x‖^2

private theorem roll_dir (f g : Test Ω) {ε : ℝ} (he : 0 < ε)
    {K : Set Plane} (ho : IsOpen K) (hg : ∀ x ∈ K, g x = 1) :
    dir (roll f g ε he) + (∫ x in K, logDir f x ∂Ω.measure) ≤ dir f + dir g := by
  let w := roll f g ε he
  let D := fun (v : Test Ω) (x : Plane) => ‖fderiv ℝ v x‖^2
  have hi (v : Test Ω) : Integrable (D v) Ω.measure :=
    int_cont Ω (SpecGeo.Pullback.grad_continuous v)
  have hl : Integrable (logDir f) Ω.measure :=
    int_cont Ω ((f.contDiff.arsinh.continuous_fderiv (by simp)).norm.pow 2)
  have pt (x : Plane) : D w x + K.indicator (logDir f) x ≤ D f x + D g x := by
    by_cases hk : x ∈ K
    · have ge : g =ᶠ[𝓝 x] fun _ => (1:ℝ) := by filter_upwards [ho.mem_nhds hk] with y hy using hg y hy
      have dg : fderiv ℝ g x = 0 := by rw [ge.fderiv_eq]; simp
      have hs := (f.contDiff.differentiable (by simp) x).hasFDerivAt.arsinh
      rw [indicator_of_mem hk]
      unfold logDir D w
      rw [hs.fderiv,dg,norm_zero,zero_pow (by decide),add_zero,Reference.norm_proj,
        Reference.norm_proj,Reference.norm_proj]
      simp only [coordRoll f g he,hg x hk,dg,zero_apply,mul_zero,add_zero,
        smul_apply,smul_eq_mul]
      linarith only [gain (f x) (fderiv ℝ f x (axis 0)) ε,gain (f x) (fderiv ℝ f x (axis 1)) ε]
    · rw [indicator_of_notMem hk,add_zero]
      unfold D w
      rw [Reference.norm_proj,Reference.norm_proj,Reference.norm_proj,coordRoll,coordRoll]
      linarith only [basic (f x) (g x) (fderiv ℝ f x (axis 0)) (fderiv ℝ g x (axis 0)) ε he,
        basic (f x) (g x) (fderiv ℝ f x (axis 1)) (fderiv ℝ g x (axis 1)) ε he]
  have H := integral_mono ((hi w).add (hl.indicator ho.measurableSet)) ((hi f).add (hi g)) pt
  simp only [Pi.add_apply] at H
  rw [integral_add (hi w) (hl.indicator ho.measurableSet),integral_indicator ho.measurableSet,
      integral_add (hi f) (hi g)] at H
  exact H

/-- The bound remains uniform even if the test approaches a first eigenfunction
and is rescaled by an arbitrarily large constant. -/
theorem log_energy (f g : Test Ω) {K : Set Plane} (ho : IsOpen K) (hg : ∀ x ∈ K, g x = 1) :
    (∫ x in K, logDir f x ∂Ω.measure) ≤ dir f - SpecGeo.level Ω 1 * total f + dir g := by
  let r := dir f + dir g - ∫ x in K, logDir f x ∂Ω.measure
  let l := SpecGeo.level Ω 1
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, l * total f ≤ (1+ε)*r + l * (Ω.measure.real univ * ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    have hl : 0 < l := SpecGeo.level_pos Ω 1
    have hd : l * total (roll f g ε he) ≤ r :=
      (least _).trans (le_sub_iff_add_le.mpr (roll_dir f g he ho hg))
    linarith only [mul_le_mul_of_nonneg_left (roll_mass f g he) hl.le,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+ε by positivity)]
  have H := le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun ε : ℝ => (1+ε)*r + l * (Ω.measure.real univ * ε)) (𝓝[>] 0)
      (𝓝 ((1+0)*r + l * (Ω.measure.real univ * 0))) from
        (Continuous.continuousWithinAt (by fun_prop :
          Continuous (fun ε : ℝ => (1+ε)*r + l * (Ω.measure.real univ * ε))))) h
  unfold r l at H
  linarith

end TriangleSimplicity.First
