import TriangleSimplicity.EdgeFlux
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open Lattice
variable (G : Frame) {d : ℕ} {q : Label}

/-- Include boundary nodes. The ordinary Dirichlet basis in ShapeAnalysis
only uses the strictly interior ones. -/
private theorem unit_value (i : Fin 3) {x : Plane} (hx : x ∈ region G.triangle) :
    (G.roof 0 (unit i)).hat x = G.weight i x := by
  have hw := G.mem_region.mp hx
  have top : 1-G.gap 0 (unit i) i x = G.weight i x := by
    simp only [Frame.gap,pow_zero,one_mul,unit,if_pos,Int.cast_one,
      abs_of_nonpos (sub_nonpos.mpr (G.weight_le_one hx i))]
    ring
  apply le_antisymm (max_le ((G.roof_bound _ _ i x).trans top.le) (hw i).le)
  apply le_max_of_le_left
  apply G.le_roof.mpr
  intro j
  by_cases h : j = i
  · exact h.symm ▸ top.ge
  simp only [Frame.gap,pow_zero,one_mul,unit,if_neg h,Int.cast_zero,sub_zero,abs_of_pos (hw j)]
  have ht := G.total x
  rw [Fin.sum_univ_three] at ht
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith [hw 0,hw 1,hw 2]

theorem value (hq : ∑ i, q i = 2^d) (j : Fin (4^d)) {x : Plane}
    (hx : x ∈ region (G.leaf d j).triangle) :
    (G.roof d q).hat x = (G.leaf d j).localFn (slot d j q) x := by
  rw [Roof.hat,G.leaf_roof d j]
  let H := G.leaf d j
  change (H.roof 0 (localLabel d j q)).hat x = _
  unfold slot
  cases h : pick (localLabel d j q) with
  | some i =>
    rw [pick_some.mp h]
    exact unit_value H i hx
  | none =>
    obtain ⟨i,hi⟩ := bad_of_none (local_sum hq j) h
    apply max_eq_right
    refine (H.roof_bound _ _ i x).trans ?_
    rw [Frame.gap,pow_zero,one_mul,sub_nonpos]
    rcases hi with e|e
    · have a : (localLabel d j q i:ℝ) ≤ -1 := by exact_mod_cast e
      exact le_trans (by linarith [H.mem_region.mp hx i]) (le_abs_self _)
    have a : (2:ℝ) ≤ localLabel d j q i := by exact_mod_cast e
    exact le_trans (by linarith [H.weight_le_one hx i]) (neg_le_abs _)

def slope (d : ℕ) (j : Fin (4^d)) (q : Label) (a : Plane) :=
  inner ℝ ((G.leaf d j).localGrad (slot d j q)) a

theorem derivative_eq (hq : ∑ i, q i = 2^d) (j : Fin (4^d)) {x : Plane}
    (hx : x ∈ region (G.leaf d j).triangle) (a : Plane) :
    (G.roof d q).diff x a = slope G d j q a := by
  have h := ((region_open _).eventually_mem hx).mono (fun y hy => value G hq j hy)
  unfold slope
  cases e : slot d j q with
  | none =>
    have hz := value G hq j hx
    rw [e] at hz
    rw [(G.roof d q).diff_zero hz,Frame.localGrad,inner_zero_left]
    rfl
  | some i =>
    rw [e] at h
    have hd := ((G.leaf d j).weight_deriv i x).congr_of_eventuallyEq h
    have hp := (G.leaf d j).mem_region.mp hx i
    have he : (G.roof d q).hat x = (G.leaf d j).weight i x := h.self_of_nhds
    rw [(G.roof d q).diff_eq (he.symm ▸ hp) hd,Frame.localGrad,Frame.normal,
      InnerProductSpace.toDual_symm_apply]

end TriangleSimplicity.Edge
