import ShapeAnalysis.Analysis.ConformingHat

/-! The positive part of a minimum of affine functions, supported in a
subregion of the Dirichlet domain. The active slope need not be unique. -/
noncomputable section
open Set Filter Topology MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM

structure Roof where
  f : Plane → ℝ
  D : Plane → Plane →L[ℝ] ℝ
  approx : Approx f D
  cont : Continuous f
  support (x y) : f y ≤ f x + D x (y-x)

namespace Roof

def plane (p : Plane →ᵃ[ℝ] ℝ) : Roof where
  f := p
  D _ := p.linear.toContinuousLinearMap
  approx := by
    have e : ⇑p = fun x => p 0 + p.linear.toContinuousLinearMap x := by
      funext x
      exact (congrFun p.decomp x).trans (add_comm _ _)
    rw [e]
    exact affine _ _
  cont := p.continuous_of_finiteDimensional
  support x y := by
    change p y ≤ p x + p.linear (y-x)
    rw [map_sub]
    have e (z) : p z = p.linear z + p 0 := congrFun p.decomp z
    rw [e y,e x]
    linarith

def meet (A B : Roof) : Roof where
  f x := min (A.f x) (B.f x)
  D := chooseSlope A.f B.f A.D B.D
  approx := A.approx.minimum B.approx
  cont := A.cont.min B.cont
  support x y := by
    unfold chooseSlope
    split_ifs with h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (A.support x y)
    rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans (B.support x y)

variable (R : Roof)

def hat (x : Plane) := max (R.f x) 0
def diff (x : Plane) := if 0 < R.f x then R.D x else 0
def grad (x : Plane) := (InnerProductSpace.toDual ℝ Plane).symm (R.diff x)

theorem hat_cont : Continuous R.hat := R.cont.max continuous_const

theorem diff_eq {x : Plane} {p : Plane →L[ℝ] ℝ}
    (h : 0 < R.hat x) (hd : HasFDerivAt R.hat p x) : R.diff x = p := by
  have hp : 0 < R.f x := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have he : R.f =ᶠ[𝓝 x] R.hat :=
    (R.cont.continuousAt.eventually (lt_mem_nhds hp)).mono
      fun y hy => (max_eq_left (le_of_lt hy)).symm
  have hm : IsLocalMax (R.f - ⇑(R.D x)) x := by
    apply Eventually.of_forall
    intro y
    change R.f y - R.D x y ≤ R.f x - R.D x x
    have hs := R.support x y
    rw [map_sub] at hs
    linarith
  rw [diff,if_pos hp]
  exact (sub_eq_zero.mp (hm.hasFDerivAt_eq_zero
    ((hd.congr_of_eventuallyEq he).sub (R.D x).hasFDerivAt))).symm

theorem diff_zero {x : Plane} (h : R.hat x = 0) : R.diff x = 0 := by
  exact if_neg (not_lt.mpr ((le_max_left _ _).trans h.le))

variable {Ω : EuclideanDomain 2}
  (inside : ∀ x, 0 < R.f x → x ∈ (Ω.carrier : Set Plane))

def test (inside : ∀ x, 0 < R.f x → x ∈ (Ω.carrier : Set Plane)) (n : ℕ) : Test Ω where
  toFun := R.approx.cut n
  contDiff' := R.approx.cut_smooth n
  tsupport_subset' := fun x hx => inside x (R.approx.cut_support R.cont n hx)
  hasCompactSupport' := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _, ?_⟩
    exact Ω.isBounded_carrier.subset (fun x hx => inside x (R.approx.cut_support R.cont n hx))

private theorem outside {x : Plane} (h : ¬0 < R.f x) (n : ℕ) :
    x ∉ tsupport (R.approx.cut n) := fun hx => h (R.approx.cut_support R.cont n hx)

include inside in
theorem realization (hu : ∀ x, R.f x ≤ 1) :
    ∃ u : zeroGraph Ω, ⇑(valueZero Ω u) =ᵐ[Ω.measure] R.hat ∧
      ⇑(gradZero Ω u) =ᵐ[Ω.measure] R.grad := by
  let φ := R.test inside
  have hb (n x) : ‖φ n x‖ ≤ 1 := by
    change ‖R.approx.cut n x‖ ≤ 1
    by_cases h : 0 < R.f x
    · obtain ⟨ha,hb⟩ := R.approx.cut_bound n x h
      rw [Real.norm_of_nonneg ha]
      exact hb.trans (hu x)
    rw [image_eq_zero_of_notMem_tsupport (R.outside h n),norm_zero]
    exact zero_le_one
  have ht (x) : Tendsto (fun n => φ n x) atTop (𝓝 (R.hat x)) := by
    unfold hat
    by_cases h : 0 < R.f x
    · rw [max_eq_left h.le]
      exact (R.approx.cut_limit x h).1
    rw [max_eq_right (le_of_not_gt h)]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (image_eq_zero_of_notMem_tsupport (R.outside h n)).symm)
  obtain ⟨v,hv,tv⟩ := bounded_limit (fun n => valTest Ω (φ n)) (fun _ => valTest_ae Ω _)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall ht)
  let T := (InnerProductSpace.toDual ℝ Plane).symm
  have hg (n x) : ‖T (fderiv ℝ (φ n) x)‖ ≤ profile_bound.choose * R.approx.C := by
    rw [T.norm_map]
    exact R.approx.cut_grad_bound n x
  have tg (x) : Tendsto (fun n => T (fderiv ℝ (φ n) x)) atTop (𝓝 (R.grad x)) := by
    refine tendsto_const_nhds.congr' ?_
    unfold grad diff
    split_ifs with h
    · exact (R.approx.cut_limit x h).2.mono fun n hn => congrArg T hn.symm
    exact Eventually.of_forall fun n =>
      congrArg T (fderiv_of_notMem_tsupport ℝ (R.outside h n)).symm
  obtain ⟨g,hg,tg⟩ := bounded_limit (fun n => gradTest Ω (φ n)) (fun _ => Tent.grad_ae _)
    (fun n => Eventually.of_forall (hg n)) (Eventually.of_forall tg)
  exact graph_limit φ hv hg tv tg

end Roof
end ShapeAnalysis.FEM
