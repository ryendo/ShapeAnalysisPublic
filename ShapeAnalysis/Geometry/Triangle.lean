import ShapeAnalysis.Geometry.Symmetry
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Measure

/-! Planar triangles with their actual open interiors and Euclidean area. -/
open Set MeasureTheory
open scoped Pointwise

namespace ShapeAnalysis

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Triangle := Affine.Triangle ℝ Plane

/-- Multiplication about the origin as an invertible affine map. -/
noncomputable def dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (hc : 0 < c) : E ≃ᴬ[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E c hc.ne').toContinuousLinearEquiv.toContinuousAffineEquiv

namespace Triangle

variable (T : Triangle)

def region : Set Plane := interior (convexHull ℝ (range T.points))

theorem region_open : IsOpen (region T) := isOpen_interior

theorem region_convex : Convex ℝ (region T) := (convex_convexHull ℝ _).interior

theorem region_nonempty : (region T).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp [Plane]

theorem region_bounded : Bornology.IsBounded (region T) :=
  ((Set.finite_range T.points).isCompact_convexHull ℝ).isBounded.subset interior_subset

theorem region_reindex (σ : Equiv.Perm (Fin 3)) :
    region (T.reindex σ) = region T := by
  rw [region, Affine.Simplex.reindex_range_points]
  rfl

noncomputable def transform (e : Plane ≃ᴬ[ℝ] Plane) : Triangle :=
  T.map e.toAffineEquiv.toAffineMap e.injective

theorem region_transform (e : Plane ≃ᴬ[ℝ] Plane) :
    region (transform T e) = e '' region T := by
  change interior (convexHull ℝ (Set.range (e ∘ T.points))) = _
  rw [Set.range_comp]
  have ha : convexHull ℝ (e '' Set.range T.points) = e '' convexHull ℝ (Set.range T.points) :=
    (e.toAffineEquiv.toAffineMap.image_convexHull _).symm
  rw [ha]
  exact (e.toHomeomorph.image_interior _).symm

/-- Congruence of the open sets includes translations and reflections. -/
def congruence : Setoid Triangle where
  r A B := ∃ e : Plane ≃ᵃⁱ[ℝ] Plane, e '' region A = region B
  iseqv := by
    refine ⟨fun A => ⟨AffineIsometryEquiv.refl ℝ Plane, Set.image_id _⟩, ?_, ?_⟩
    · rintro A B ⟨e, he⟩
      refine ⟨e.symm, ?_⟩
      rw [← he, Set.image_image]
      simp
    · rintro A B C ⟨e, he⟩ ⟨f, hf⟩
      refine ⟨e.trans f, ?_⟩
      rw [← hf, ← he, Set.image_image]
      rfl

theorem reindex_congruent (σ : Equiv.Perm (Fin 3)) : congruence.r (T.reindex σ) T :=
  ⟨AffineIsometryEquiv.refl ℝ Plane, (Set.image_id _).trans (region_reindex T σ)⟩

noncomputable def area : ℝ := volume.real (region T)

theorem area_pos : 0 < area T :=
  ENNReal.toReal_pos ((region_open T).measure_pos volume (region_nonempty T)).ne'
    (region_bounded T).measure_lt_top.ne

noncomputable def scale (c : ℝ) (hc : 0 < c) : Triangle :=
  transform T (dilation c hc)

theorem region_scale (c : ℝ) (hc : 0 < c) :
    region (scale T c hc) = c • region T := by
  rw [scale, region_transform]
  rfl

theorem area_scale (c : ℝ) (hc : 0 < c) :
    area (scale T c hc) = c ^ 2 * area T := by
  rw [area, region_scale, measureReal_def, Measure.addHaar_smul_of_nonneg volume hc.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Plane, area, measureReal_def]

noncomputable def unitFactor := (Real.sqrt (area T))⁻¹

theorem unitFactor_pos : 0 < unitFactor T := inv_pos.mpr (Real.sqrt_pos.mpr (area_pos T))

noncomputable def normalize : Triangle := scale T (unitFactor T) (unitFactor_pos T)

@[simp] theorem area_normalize : area (normalize T) = 1 := by
  rw [normalize, area_scale, unitFactor, inv_pow, Real.sq_sqrt (area_pos T).le,
    inv_mul_cancel₀ (area_pos T).ne']

def unitArea : Set Triangle := {U | area U = 1}

theorem normalize_mem : normalize T ∈ unitArea := area_normalize T

/-- Every triangle has a unit-area representative obtained by a positive homothety. -/
theorem unitArea_representative :
    ∃ U ∈ unitArea, ∃ c : ℝ, ∃ _ : 0 < c, region U = c • region T :=
  ⟨normalize T, normalize_mem T, _, unitFactor_pos T, region_scale T _ _⟩

end Triangle
end ShapeAnalysis
