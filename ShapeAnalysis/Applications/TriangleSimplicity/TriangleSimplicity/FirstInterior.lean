import TriangleSimplicity.FirstEnergy
noncomputable section
open ShapeAnalysis ShapeAnalysis.FEM ShapeAnalysis.Triangle
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.First

def core (T : Triangle) (r : ℝ) : Set Plane :=
  ⋂ i : Fin 3, (T.frame.weight i) ⁻¹' Ioi r

variable (T : Triangle) {r : ℝ}

theorem core_iff {x : Plane} : x ∈ core T r ↔ ∀ i, r < T.frame.weight i x := mem_iInter

theorem core_open : IsOpen (core T r) :=
  isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_iff_continuousAt.mpr (fun x => (T.frame.weight_deriv i x).continuousAt))

theorem core_convex : Convex ℝ (core T r) :=
  convex_iInter fun i => (convex_Ioi r).affine_preimage (T.frame.weight i)

theorem core_sub (hr : 0 < r) : core T r ⊆ region T := by
  intro x hx
  exact T.frame.mem_region.mpr fun i => hr.trans ((core_iff T).mp hx i)

private def gate (r : ℝ) (i : Fin 3) (x : Plane) :=
  smoothTransition (2*T.frame.weight i x/r-1)

private theorem gate_smooth (i : Fin 3) : ContDiff ℝ ∞ (gate T r i) := by
  have h : ContDiff ℝ ∞ (T.frame.weight i) := by
    rw [show ⇑(T.frame.weight i) = fun x => T.frame.covector i x + T.frame.weight i 0 from
      funext (fun x => congrFun (T.frame.weight i).decomp x)]
    exact (T.frame.covector i).contDiff.add contDiff_const
  exact Real.smoothTransition.contDiff.comp (((contDiff_const.mul h).div_const _).sub contDiff_const)

private def cut (r : ℝ) (x : Plane) := ∏ i : Fin 3, gate T r i x

private theorem cut_support (hr : 0 < r) : tsupport (cut T r) ⊆ region T := by
  intro x hx
  apply T.frame.mem_region.mpr
  intro i
  have h : tsupport (cut T r) ⊆ {y | r/2 ≤ T.frame.weight i y} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_iff_continuousAt.mpr (fun x => (T.frame.weight_deriv i x).continuousAt)))
    intro y hy
    change r/2 ≤ T.frame.weight i y
    by_contra! hn
    apply hy
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos,div_le_iff₀ hr]; linarith
  have he : r/2 ≤ T.frame.weight i x := h hx
  linarith

def cutoff (hr : 0 < r) : Test (domain T) where
  toFun := cut T r
  contDiff' := by
    unfold cut
    simp only [Fin.prod_univ_three]
    exact ((gate_smooth T 0).mul (gate_smooth T 1)).mul (gate_smooth T 2)
  hasCompactSupport' :=
    (region_bounded T).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      ((cut_support T hr).trans subset_closure)
  tsupport_subset' := cut_support T hr

theorem cutoff_eq (hr : 0 < r) (x : Plane) (hx : x ∈ core T r) : cutoff T hr x = 1 := by
  change ∏ i : Fin 3, gate T r i x = 1
  refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le,le_div_iff₀ hr]
  linarith [(core_iff T).mp hx i]

/-- On each interior triangle the variance bound is uniform over tests
with bounded excess above the ground-state energy. -/
theorem uniform (hr : 0 < r) (hne : (core T r).Nonempty) :
    ∃ C : ℝ, ∀ f : Test (domain T),
      dir f - SpecGeo.level (domain T) 1 * total f ≤ 1 →
      ∃ a : ℝ, (∫ x in core T r, (arsinh (f x)-a)^2) ≤ C := by
  let U : SpectralGeometry.EuclideanDomain 2 :=
    ⟨by decide,⟨core T r,core_open T⟩,hne,(region_bounded T).subset (core_sub T hr)⟩
  obtain ⟨d,hd⟩ := Metric.isBounded_iff.mp U.isBounded_carrier
  have hw : ∀ x ∈ (U.carrier : Set Plane), ∀ y ∈ (U.carrier : Set Plane), ‖y-x‖ ≤ d :=
    fun x hx y hy => by rw [← dist_eq_norm]; exact hd hy hx
  refine ⟨d^2*(1+dir (cutoff T hr)),fun f hf => ⟨Cell.average U (fun x => arsinh (f x)),?_⟩⟩
  have h := log_energy f (cutoff T hr) (core_open T) (cutoff_eq T hr)
  have m : (domain T).measure.restrict (core T r) = U.measure :=
    Measure.restrict_restrict_of_subset (core_sub T hr)
  rw [m] at h
  exact (Cell.mean_error U (core_convex T) hw f.contDiff.arsinh).trans
    (mul_le_mul_of_nonneg_left (h.trans (add_le_add_left hf _)) (sq_nonneg _))

end TriangleSimplicity.First
