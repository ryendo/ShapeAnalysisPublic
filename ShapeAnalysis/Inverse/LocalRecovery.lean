import ShapeAnalysis.Inverse.RatioJacobian
import ShapeAnalysis.Variation.StrictTriangle

/-! Local recovery of a triangle from nearby values of both spectral ratios. -/
open Filter Topology SpectralGeometry
namespace ShapeAnalysis

/-- The same neighborhood works for all pairs of parameters and for existence
and uniqueness of solutions for every sufficiently close observation. -/
def LocalRecovery {E F : Type*} [NormedAddCommGroup E] [MetricSpace F] (f : E → F) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C ∧
    (∀ x y, ‖x‖ < r → ‖y‖ < r → dist x y ≤ C * dist (f x) (f y)) ∧
    ∀ᶠ w in 𝓝 (f 0), ∃! z, ‖z‖ < r ∧ f z = w

theorem localRecovery_of_strict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {L : E →L[ℝ] F}
    (hf : HasStrictFDerivAt f L 0) (hi : Function.Injective L)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) : LocalRecovery f := by
  obtain ⟨K,hK,h⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have hk : 0 < (K:ℝ) := hK
  obtain ⟨s,hs,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.isLittleO.bound (show 0 < 1/(2*(K:ℝ)) by positivity))
  let r := min s 1
  have hr : 0 < r := lt_min hs zero_lt_one
  have key (x y : E) (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
      dist x y ≤ 2*K * dist (f x) (f y) := by
    have ha := hb (x,y) (by
      rw [Metric.mem_ball,Prod.dist_eq]
      simp only [dist_zero_right]
      exact (max_lt hx hy).trans_le (min_le_left _ _))
    have hg := h.le_mul_dist x y
    simp only [dist_eq_norm,ContinuousLinearMap.coe_coe,← map_sub] at hg
    have he := norm_le_norm_sub_add (L (x-y)) (f x - f y)
    rw [norm_sub_rev] at he
    have hm := hg.trans (mul_le_mul_of_nonneg_left (he.trans
      (add_le_add_left ha _)) hk.le)
    rw [dist_eq_norm,dist_eq_norm]
    field_simp at hm
    linarith
  refine ⟨r,2*K,hr,min_le_right _ _,by positivity,key,?_⟩
  have ht : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi)
  have ho : f '' Metric.ball 0 r ∈ 𝓝 (f 0) := by
    rw [← hf.map_nhds_eq_of_surj ht]
    exact image_mem_map (Metric.ball_mem_nhds _ hr)
  filter_upwards [ho] with w hw
  obtain ⟨z,hz,rfl⟩ := hw
  rw [Metric.mem_ball,dist_zero_right] at hz
  refine ⟨z,⟨hz,rfl⟩,?_⟩
  intro y hy
  have h' := key y z hy.1 hz
  simpa [hy.2] using h'

namespace Triangle

def StrictLevel (T : Triangle) (k : SpectralIndex) : Prop :=
  let f := fun z => (T.vary z).eigenvalue k
  HasStrictFDerivAt f (fderiv ℝ f 0) 0

theorem localRecovery {T : Triangle} (h₁ : T.StrictLevel 1) (h₂ : T.StrictLevel 2)
    (h₃ : T.StrictLevel 3) (hd : T.logRatioDet ≠ 0) : LocalRecovery T.ratioMap := by
  unfold StrictLevel at h₁ h₂ h₃
  dsimp only at h₁ h₂ h₃
  have hi := (ratioMap_derivative h₁.hasFDerivAt.differentiableAt
    h₂.hasFDerivAt.differentiableAt h₃.hasFDerivAt.differentiableAt hd).2
  have ha := (hasStrictFDerivAt_inv ((T.vary 0).eigenvalue_pos 1).ne').comp 0 h₁
  have hs : HasStrictFDerivAt T.ratioMap (fderiv ℝ T.ratioMap 0) 0 := by
    have h := (h₂.mul ha).prodMk (h₃.mul ha)
    unfold ratioMap ratios
    simp only [div_eq_mul_inv]
    simp only [Pi.mul_apply] at h
    rw [h.hasFDerivAt.fderiv]
    exact h
  exact localRecovery_of_strict hs hi (by simp [Plane,Module.finrank_prod])

end Triangle
end ShapeAnalysis
