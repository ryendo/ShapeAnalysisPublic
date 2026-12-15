import ShapeAnalysis.Geometry.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A three-element conforming fan specified by barycentric coordinates. -/
noncomputable section
open Set Topology Filter
namespace ShapeAnalysis.FEM

/-- Barycentric data including an explicit inverse to interpolation. -/
structure Frame where
  vertex : Fin 3 → Plane
  weight : Fin 3 → Plane →ᵃ[ℝ] ℝ
  node (i j) : weight i (vertex j) = if i = j then 1 else 0
  total (x) : ∑ i, weight i x = 1
  reconstruct (x) : ∑ i, weight i x • vertex i = x

namespace Frame
variable (F : Frame)

theorem independent : AffineIndependent ℝ F.vertex := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ F.vertex).mpr
  intro u v hu hv h
  funext i
  have he := congrArg (F.weight i) h
  rw [Finset.map_affineCombination _ _ _ hu, Finset.map_affineCombination _ _ _ hv,
    Finset.affineCombination_eq_linear_combination _ _ _ hu,
    Finset.affineCombination_eq_linear_combination _ _ _ hv] at he
  simpa [Function.comp_def, F.node] using he

def triangle : Triangle := ⟨F.vertex, F.independent⟩

def hull := convexHull ℝ (range F.vertex)

theorem mem_hull {x : Plane} : x ∈ F.hull ↔ ∀ i, 0 ≤ F.weight i x := by
  constructor
  · intro hx i
    have h : range F.vertex ⊆ F.weight i ⁻¹' Ici 0 := by
      rintro _ ⟨j,rfl⟩
      simp [F.node]
      split <;> norm_num
    exact convexHull_min h ((convex_Ici _).affine_preimage _) hx
  · intro hx
    exact F.reconstruct x ▸ (convex_convexHull ℝ (range F.vertex)).sum_mem
      (fun i _ => hx i) (F.total x) (fun i _ => subset_convexHull ℝ _ (mem_range_self i))

theorem mem_region {x : Plane} :
    x ∈ Triangle.region F.triangle ↔ ∀ i, 0 < F.weight i x := by
  change x ∈ interior F.hull ↔ _
  constructor
  · intro hx i
    have h := F.mem_hull.mp (interior_subset hx) i
    by_contra! hn
    have he := h.antisymm hn
    let p : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x (F.vertex i)
    have ht : Tendsto p (𝓝[<] 0) (𝓝 x) := by
      simpa [p] using (p.continuous_of_finiteDimensional.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Iio 0))
    obtain ⟨t, h₁, h₂⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and
      (eventually_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have hh := F.mem_hull.mp h₁ i
    unfold p at hh
    rw [AffineMap.apply_lineMap, ← he, F.node, if_pos rfl, AffineMap.lineMap_apply_module] at hh
    simp at hh
    exact (not_lt_of_ge hh) h₂
  · intro hx
    have hop : IsOpen {y | ∀ i, 0 < F.weight i y} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        (F.weight i).continuous_of_finiteDimensional
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hop.mem_nhds hx) fun y hy => F.mem_hull.mpr fun i => (hy i).le)

/-- Replacing vertex i by the origin gives the element opposite vertex i
when all three coordinates at the origin equal one third. -/
def element (center : ∀ i, F.weight i 0 = 1/3) (i : Fin 3) : Frame where
  vertex j := if i = j then 0 else F.vertex j
  weight j := if i = j then (3:ℝ) • F.weight i else F.weight j - F.weight i
  node j k := by
    by_cases hj : i = j
    · subst j
      split_ifs <;> simp_all [F.node]
    · by_cases hk : i = k
      · subst k
        simp [hj, Ne.symm hj, center]
      · simp [hj, hk, F.node]
  total x := by
    have h := F.total x
    rw [Fin.sum_univ_three] at h
    fin_cases i <;> simp [Fin.sum_univ_three] <;> linarith
  reconstruct x := by
    have h := F.reconstruct x
    have h0 := F.reconstruct 0
    simp only [Fin.sum_univ_three, center] at h h0
    have hv : F.vertex 0 + F.vertex 1 + F.vertex 2 = 0 := by
      linear_combination (norm := module) (3:ℝ) • h0
    fin_cases i <;> simp [Fin.sum_univ_three] <;>
      first
      | linear_combination (norm := module) h - F.weight 0 x • hv
      | linear_combination (norm := module) h - F.weight 1 x • hv
      | linear_combination (norm := module) h - F.weight 2 x • hv

variable (center : ∀ i, F.weight i 0 = 1/3)

theorem mem_element (i : Fin 3) (x : Plane) :
    x ∈ (F.element center i).hull ↔ 0 ≤ F.weight i x ∧ ∀ j, F.weight i x ≤ F.weight j x := by
  rw [mem_hull]
  constructor
  · intro h
    have hi := h i
    simp [element] at hi
    refine ⟨by linarith, fun j => ?_⟩
    by_cases he : i = j
    · exact he ▸ le_rfl
    · simpa [element, he] using h j
  · rintro ⟨h,h'⟩ j
    by_cases he : i = j
    · subst j; simp [element]; linarith
    · simpa [element, he] using h' j

theorem cover : (⋃ i, (F.element center i).hull) = F.hull := by
  ext x
  rw [mem_iUnion, mem_hull]
  constructor
  · rintro ⟨i, hi⟩ j
    obtain ⟨hp,h⟩ := (F.mem_element center i x).mp hi
    exact hp.trans (h j)
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => F.weight j x)
      Finset.univ_nonempty
    exact ⟨i, (F.mem_element center i x).mpr ⟨h i, fun j => hi j (Finset.mem_univ _)⟩⟩

theorem disjoint {i j : Fin 3} (hne : i ≠ j) :
    Disjoint (Triangle.region (F.element center i).triangle)
      (Triangle.region (F.element center j).triangle) := by
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  have ha := (F.element center i).mem_region.mp hi j
  have hb := (F.element center j).mem_region.mp hj i
  simp [element, hne, Ne.symm hne] at ha hb
  exact ha.not_ge hb.le

end Frame
end ShapeAnalysis.FEM
