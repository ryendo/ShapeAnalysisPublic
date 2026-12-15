import TriangleSimplicity.EdgeSmooth
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

/-- Uniform bounds for passing from smooth approximants to both hats and
their directional derivatives, including those at boundary vertices. -/
structure Limit (F : ℕ → Plane → ℝ) (f : Plane → ℝ) : Prop where
  cont (n) : Continuous (F n)
  bound : ∃ C : ℝ, ∀ n x, ‖F n x‖ ≤ C
  conv (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x))

theorem Limit.mul {F G f g} (h : Limit F f) (k : Limit G g) :
    Limit (fun n x => F n x * G n x) (fun x => f x * g x) := by
  refine ⟨fun n => (h.cont n).mul (k.cont n),?_,fun x => (h.conv x).mul (k.conv x)⟩
  obtain ⟨C,hc⟩ := h.bound
  obtain ⟨D,hd⟩ := k.bound
  refine ⟨C*D,fun n x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc n x) (hd n x) (norm_nonneg _) ((norm_nonneg _).trans (hc n x))

theorem Limit.integral {F f} (h : Limit F f) {g : Plane → ℝ} (hg : Continuous g)
    (Ω : EuclideanDomain 2) :
    Tendsto (fun n => ∫ x, F n x * g x ∂Ω.measure) atTop (𝓝 (∫ x, f x * g x ∂Ω.measure)) := by
  obtain ⟨C,hc⟩ := h.bound
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖g x‖)
    (fun n => ((h.cont n).mul hg).aestronglyMeasurable)
    ((int_cont Ω hg).norm.const_mul _) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => (h.conv x).mul tendsto_const_nhds)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc n x) (norm_nonneg _)

theorem hat_limit (R : Roof) (hR : ∀ x, R.f x ≤ 1) : Limit R.approx.cut R.hat := by
  have out {x : Plane} (h : ¬0 < R.f x) (n) : x ∉ tsupport (R.approx.cut n) :=
    fun e => h (R.approx.cut_support R.cont n e)
  refine ⟨fun n => (R.approx.cut_smooth n).continuous, ⟨1,fun n x => ?_⟩,fun x => ?_⟩
  · by_cases h : 0 < R.f x
    · obtain ⟨ha,hb⟩ := R.approx.cut_bound n x h
      rw [Real.norm_of_nonneg ha]
      exact hb.trans (hR x)
    rw [image_eq_zero_of_notMem_tsupport (out h n),norm_zero]
    exact zero_le_one
  unfold Roof.hat
  by_cases h : 0 < R.f x
  · rw [max_eq_left h.le]
    exact (R.approx.cut_limit x h).1
  rw [max_eq_right (le_of_not_gt h)]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (image_eq_zero_of_notMem_tsupport (out h n)).symm)

theorem slope_limit (R : Roof) (a : Plane) :
    Limit (fun n => der (R.approx.cut n) a) (fun x => R.diff x a) := by
  refine ⟨fun n => (smooth_der (R.approx.cut_smooth n) a).continuous,
    ⟨profile_bound.choose * R.approx.C * ‖a‖, fun n x => ?_⟩, fun x => ?_⟩
  · exact ((fderiv ℝ (R.approx.cut n) x).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (R.approx.cut_grad_bound n x) (norm_nonneg _))
  refine tendsto_const_nhds.congr' ?_
  unfold Roof.diff
  split_ifs with h
  · exact (R.approx.cut_limit x h).2.mono fun n hn => DFunLike.congr_fun hn.symm a
  exact Eventually.of_forall fun n => DFunLike.congr_fun
    (fderiv_of_notMem_tsupport ℝ
      (show x ∉ tsupport (R.approx.cut n) from fun e => h (R.approx.cut_support R.cont n e))).symm a

theorem balance (R S : Roof) (hR : ∀ x, R.f x ≤ 1) (a b : Plane) (φ : Test Ω) :
    (∫ x, R.hat x * S.diff x b * der φ a x ∂Ω.measure) -
    (∫ x, R.hat x * S.diff x a * der φ b x ∂Ω.measure) =
    (∫ x, R.diff x b * S.diff x a * φ x ∂Ω.measure) -
    (∫ x, R.diff x a * S.diff x b * φ x ∂Ω.measure) := by
  have i (u v) := ((hat_limit R hR).mul (slope_limit S v)).integral
    (smooth_der φ.contDiff u).continuous Ω
  have j (u v) := ((slope_limit R u).mul (slope_limit S v)).integral
    φ.contDiff.continuous Ω
  exact tendsto_nhds_unique ((i a b).sub (i b a)) (((j b a).sub (j a b)).congr'
    (Eventually.of_forall fun n => (smooth_balance (R.approx.cut_smooth n)
      (S.approx.cut_smooth n) a b φ).symm))

end TriangleSimplicity.Edge
