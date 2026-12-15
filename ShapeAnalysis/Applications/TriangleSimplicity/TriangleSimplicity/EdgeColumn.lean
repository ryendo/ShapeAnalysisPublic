import TriangleSimplicity.EdgeTrace
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open Lattice
variable {d : ℕ}
abbrev Node (d : ℕ) := {q : Label // ∑ i, q i = 2^d}
abbrev Link (d : ℕ) := Node d × Node d

variable (G : Frame) (a b : Plane)

def rotation (j : Fin (4^d)) (p : Node d) :=
  slope G d j p.1 b • a - slope G d j p.1 a • b

def load (e : Link d) (j : Fin (4^d)) : ℝ :=
  2*(slope G d j e.1.1 b * slope G d j e.2.1 a -
     slope G d j e.1.1 a * slope G d j e.2.1 b)

def shape (e : Link d) (j : Fin (4^d)) (x : Plane) :=
  (G.leaf d j).localFn (slot d j e.1.1) x • rotation G a b j e.2 -
  (G.leaf d j).localFn (slot d j e.2.1) x • rotation G a b j e.1

private theorem half (p q : Node d) :
    ∃ (v : EuclideanGradL2 G.dom) (u : EuclideanL2 G.dom),
      (∀ j : Fin (4^d), ∀ᵐ x ∂(G.leaf d j).dom.measure,
        v x = (G.leaf d j).localFn (slot d j p.1) x • rotation G a b j q ∧
        u x = slope G d j p.1 b * slope G d j q.1 a -
              slope G d j p.1 a * slope G d j q.1 b) ∧
      ∀ w, inner ℝ v (gradZero G.dom w) = inner ℝ u (valueZero G.dom w) := by
  have top : ∀ x, (G.roof d p.1).f x ≤ 1 := fun x =>
    (G.roof_bound _ _ 0 x).trans (sub_le_self _ (abs_nonneg _))
  obtain ⟨v,u,hv,hu,h⟩ := weak _ (G.roof d q.1) top a b G.dom
  refine ⟨v,u,fun j => ?_,h⟩
  filter_upwards [ae_mono ((G.grid d).le j) (hv.and hu),ae_inside (G.leaf d j).dom]
    with x e hx
  rw [e.1,e.2,field,source,value G p.2 j hx,rotation]
  simp only [derivative_eq G p.2 j hx,derivative_eq G q.2 j hx,smul_sub,smul_smul]
  simp

/-- The difference of the two products is a rotated Whitney edge field.
The formula for its weak negative divergence holds on every refinement. -/
theorem column_exists (e : Link d) :
    ∃ v : EuclideanGradL2 G.dom,
      (∀ j, ∀ᵐ x ∂(G.leaf d j).dom.measure, v x = shape G a b e j x) ∧
      ∀ w, inner ℝ v (gradZero G.dom w) =
        inner ℝ ((G.grid d).load (load G a b e)) (valueZero G.dom w) := by
  obtain ⟨v,u,h,k⟩ := half G a b e.1 e.2
  obtain ⟨v',u',h',k'⟩ := half G a b e.2 e.1
  have he : (G.grid d).load (load G a b e) = u-u' := by
    apply Lp.ext
    change ∀ᵐ x ∂(domain G.triangle).measure,
      (G.grid d).load (load G a b e) x = (u-u') x
    have each (P : Plane → Prop) (hP : ∀ j, ∀ᵐ x ∂(G.leaf d j).dom.measure, P x) :
        ∀ᵐ x ∂(domain G.triangle).measure, P x := by
      rw [G.leaf_measure d]
      exact Measure.ae_sum_iff.mpr hP
    apply each
    intro j
    filter_upwards [(G.grid d).represents (load G a b e) j, h j, h' j,
      ae_mono ((G.grid d).le j) (Lp.coeFn_sub u u')] with x hx hy hz ht
    rw [hx,ht,Pi.sub_apply,hy.2,hz.2,load]
    ring
  refine ⟨v-v',fun j => ?_,fun w => ?_⟩
  · filter_upwards [h j,h' j,ae_mono ((G.grid d).le j) (Lp.coeFn_sub v v')] with x hx hy hz
    rw [hz,Pi.sub_apply,hx.1,hy.1]
    rfl
  rw [he,inner_sub_left,inner_sub_left,k,k']

def column (e : Link d) := (column_exists G a b e).choose

end TriangleSimplicity.Edge
