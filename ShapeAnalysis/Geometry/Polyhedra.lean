import ShapeAnalysis.Geometry.Triangle
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Finite unions of convex polytopes in arbitrary dimension, including
nonconvex polygonal regions. Distances are between the closed realizations. -/
open Set Metric Filter Topology
open scoped Pointwise
noncomputable section
namespace ShapeAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ConvexBody (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  carrier : Set E
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  full : (interior carrier).Nonempty

def ConvexBody.support (K : ConvexBody E) (f : E →L[ℝ] ℝ) := sSup (f '' K.carrier)

theorem ConvexBody.support_spec (K : ConvexBody E) (f : E →L[ℝ] ℝ) :
    IsGreatest (f '' K.carrier) (K.support f) :=
  (K.compact.image f.continuous).isGreatest_sSup
    ((K.full.mono interior_subset).image f)

variable {ι κ : Type*}

/-- The incidence relation is fixed when comparing deformations. -/
def polyhedron (faces : ι → Set κ) (v : κ → E) : Set E :=
  ⋃ i, convexHull ℝ (v '' faces i)

abbrev polygon (faces : ι → Set κ) (v : κ → Plane) := polyhedron faces v

theorem polyhedron_compact [Finite ι] [Finite κ] (faces : ι → Set κ) (v : κ → E) :
    IsCompact (polyhedron faces v) :=
  isCompact_iUnion fun i => ((faces i).toFinite.image v).isCompact_convexHull ℝ

theorem polyhedron_support (faces : ι → Set κ) (v : κ → E) (f : E →L[ℝ] ℝ) (c : ℝ) :
    (∀ x ∈ polyhedron faces v, f x ≤ c) ↔ ∀ i, ∀ j ∈ faces i, f (v j) ≤ c := by
  constructor
  · exact fun h i j hj => h _ (mem_iUnion.mpr ⟨i, subset_convexHull ℝ _ ⟨j,hj,rfl⟩⟩)
  · intro h x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact convexHull_min (t := {z | f z ≤ c}) (by
      rintro _ ⟨j,hj,rfl⟩
      exact h i j hj) (convex_halfSpace_le f.toLinearMap.isLinear c) hi

private theorem follow_vertices (faces : ι → Set κ) {v w : κ → E} {r : ℝ}
    (h : ∀ i, dist (v i) (w i) ≤ r) :
    ∀ x ∈ polyhedron faces v, ∃ y ∈ polyhedron faces w, dist x y ≤ r := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hs : v '' faces i ⊆ convexHull ℝ (w '' faces i) + closedBall (0 : E) r := by
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨w j, subset_convexHull ℝ _ ⟨j,hj,rfl⟩, v j - w j, ?_, by simp⟩
    simpa [mem_closedBall, dist_eq_norm] using h j
  obtain ⟨y,hy,z,hz,rfl⟩ := convexHull_min hs
    ((convex_convexHull ℝ _).add (convex_closedBall _ _)) hi
  exact ⟨y, mem_iUnion.mpr ⟨i,hy⟩, by simpa [mem_closedBall,dist_eq_norm] using hz⟩

theorem polyhedron_stability (faces : ι → Set κ) {v w : κ → E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, dist (v i) (w i) ≤ r) :
    hausdorffDist (polyhedron faces v) (polyhedron faces w) ≤ r :=
  hausdorffDist_le_of_mem_dist hr (follow_vertices faces h)
    (follow_vertices faces (fun i => (dist_comm _ _).le.trans (h i)))

theorem polyhedron_convergence (faces : ι → Set κ) {v : ℕ → κ → E} {w : κ → E}
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (ht : Tendsto r atTop (𝓝 0))
    (h : ∀ n i, dist (v n i) (w i) ≤ r n) :
    Tendsto (fun n => hausdorffDist (polyhedron faces (v n)) (polyhedron faces w))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => hausdorffDist_nonneg) (fun n => polyhedron_stability faces (hr n) (h n))

end ShapeAnalysis
