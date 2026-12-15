import ShapeAnalysis.Analysis.CellAverage
import ShapeAnalysis.Numerics.FEM.FanFlux

/-! From local constant approximation to a bound in the graph closure. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM

/-- A finite planar partition. Equality of measures permits interfaces of zero area. -/
structure Cells (Ω : EuclideanDomain 2) (m : ℕ) where
  cell : Fin m → EuclideanDomain 2
  convex (i) : Convex ℝ ((cell i).carrier : Set Plane)
  split : Ω.measure = Measure.sum (fun i => (cell i).measure)

namespace Cells
variable {Ω : EuclideanDomain 2} {m : ℕ} (S : Cells Ω m)

def Width (h : ℝ) := ∀ i, ∀ x ∈ ((S.cell i).carrier : Set Plane),
  ∀ y ∈ ((S.cell i).carrier : Set Plane), ‖y-x‖ ≤ h

def Represents (L : (Fin m → ℝ) →ₗ[ℝ] EuclideanL2 Ω) :=
  ∀ z i, ⇑(L z) =ᵐ[(S.cell i).measure] fun _ => z i

theorem le (i) : (S.cell i).measure ≤ Ω.measure := by
  conv_rhs => rw [S.split]
  exact Measure.le_sum _ i

theorem sum_integral {f : Plane → ℝ} (hf : Integrable f Ω.measure) :
    (∫ x, f x ∂Ω.measure) = ∑ i, ∫ x, f x ∂(S.cell i).measure := by
  rw [S.split,Measure.sum_fintype,integral_finsetSum_measure (fun i _ => hf.mono_measure (S.le i))]

variable {h : ℝ} {L : (Fin m → ℝ) →ₗ[ℝ] EuclideanL2 Ω}

theorem test_error (hd : S.Width h) (hl : S.Represents L) (φ : Test Ω) :
    ∃ z, ‖valTest Ω φ - L z‖^2 ≤ h^2 * ‖gradTest Ω φ‖^2 := by
  let z := fun i => Cell.average (S.cell i) φ
  let u := valTest Ω φ - L z
  let g := fun x => ‖fderiv ℝ φ x‖^2
  have hi : Integrable (fun x => ‖u x‖^2) Ω.measure :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp u) (by decide)
  have hg : Integrable g Ω.measure :=
    int_cont Ω ((φ.contDiff.continuous_fderiv (by simp)).norm.pow 2)
  refine ⟨z,?_⟩
  rw [norm_L2_sq u (Filter.EventuallyEq.refl _ _),norm_L2_sq _ (Tent.grad_ae φ)]
  simp only [LinearIsometryEquiv.norm_map]
  rw [S.sum_integral hi,S.sum_integral hg,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans (le_of_eq ?_) (Cell.mean_error _ (S.convex i) (hd i) φ.contDiff)
  apply integral_congr_ae
  filter_upwards [ae_mono (S.le i) (Lp.coeFn_sub (valTest Ω φ) (L z)),
    ae_mono (S.le i) (valTest_ae Ω φ), hl z i] with x hx hy hz
  change ‖(valTest Ω φ - L z) x‖^2 = _
  rw [hx,Pi.sub_apply,hy,hz,Real.norm_eq_abs,sq_abs]

theorem data (hd : S.Width h) (hl : S.Represents L) (w : zeroGraph Ω) :
    ∃ z, ‖valueZero Ω w - L z‖^2 ≤ h^2 * ‖gradZero Ω w‖^2 := by
  let U := L.range
  have ha : ‖valueZero Ω w - U.starProjection (valueZero Ω w)‖^2 ≤
      h^2 * ‖gradZero Ω w‖^2 := by
    refine (SpecGeo.Pullback.dense Ω).induction_on
      (p := fun u => ‖valueZero Ω u - U.starProjection (valueZero Ω u)‖^2 ≤
        h^2 * ‖gradZero Ω u‖^2) w ?_ ?_
    · exact isClosed_le (((valueZero Ω).continuous.sub
        (U.starProjection.continuous.comp (valueZero Ω).continuous)).norm.pow 2)
        (continuous_const.mul ((gradZero Ω).continuous.norm.pow 2))
    intro φ
    obtain ⟨z,hz⟩ := S.test_error hd hl φ
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hz
    rw [U.starProjection_minimal]
    exact ciInf_le ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩ (⟨L z,z,rfl⟩ : U)
  rw [Submodule.starProjection_apply] at ha
  obtain ⟨z,hz⟩ := (U.orthogonalProjectionOnto (valueZero Ω w)).property
  exact ⟨z,by rw [hz]; exact ha⟩

end Cells

namespace Frame
variable (F : Frame) (center : ∀ i, F.weight i 0 = 1/3)

theorem hull_ae : F.hull =ᵐ[volume] Triangle.region F.triangle := by
  have hn : ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier F.hull := by
    rw [ae_iff]
    simpa [Frame.hull] using (convex_convexHull ℝ (range F.vertex)).addHaar_frontier volume
  filter_upwards [hn] with x hx
  apply propext
  change x ∈ F.hull ↔ x ∈ interior F.hull
  exact ⟨fun h => by_contra fun hn => hx ⟨subset_closure h,hn⟩,fun h => interior_subset h⟩

def cells : Cells (Triangle.domain F.triangle) 3 where
  cell i := Triangle.domain (F.element center i).triangle
  convex i := Triangle.region_convex _
  split := by
    let U := fun i => Triangle.region (F.element center i).triangle
    have ht : Triangle.region F.triangle =ᵐ[volume] ⋃ i, U i := by
      refine F.hull_ae.symm.trans ?_
      rw [← F.cover center]
      filter_upwards [ae_all_iff.mpr (fun i => (F.element center i).hull_ae)] with x hx
      apply propext
      change x ∈ (⋃ i, (F.element center i).hull) ↔ x ∈ ⋃ i, U i
      simp only [mem_iUnion]
      exact exists_congr (fun i => Iff.of_eq (hx i))
    exact (Measure.restrict_congr_set ht).trans
      (Measure.restrict_iUnion (fun _ _ h => F.disjoint center h)
        (fun _ => (Triangle.region_open _).measurableSet))

theorem represents : (F.cells center).Represents (F.load center) := by
  intro z i
  filter_upwards [ae_mono ((F.cells center).le i) (F.load_ae center z),
    ae_inside ((F.cells center).cell i)] with x hx hi
  exact hx.trans (F.load_cell center z i x hi)

end Frame
end ShapeAnalysis.FEM
