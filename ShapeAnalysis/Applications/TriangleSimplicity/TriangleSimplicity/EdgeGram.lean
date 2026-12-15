import TriangleSimplicity.EdgeColumn
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open Lattice
variable {d : ℕ} (G : Frame) (a b : Plane)

def moment (i k : Option (Fin 3)) (v w : Plane) :=
  G.massScale 0 * ((entry Frame.massUnit i k : ℤ) : ℝ) * inner ℝ v w

private theorem integrate (i k : Option (Fin 3)) (v w : Plane) :
    (∫ x, inner ℝ (G.localFn i x • v) (G.localFn k x • w) ∂G.dom.measure) =
    moment G i k v w := by
  simp_rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  rw [integral_mul_const]
  cases i <;> cases k <;> simp [Frame.localFn,entry,Frame.weight_product,moment,
    Frame.massScale,Frame.massUnit]

private theorem integrable (i k : Option (Fin 3)) (v w : Plane) :
    Integrable (fun x => inner ℝ (G.localFn i x • v) (G.localFn k x • w)) G.dom.measure := by
  have c (u : Option (Fin 3)) : Continuous (G.localFn u) := by
    cases u with
    | none => exact continuous_const
    | some i => exact (G.weight i).continuous_of_finiteDimensional
  exact int_cont _ (((c i).smul continuous_const).inner ((c k).smul continuous_const))

def localGram (e f : Link d) (j : Fin (4^d)) :=
  let m := fun (p q r s : Node d) =>
    moment (G.leaf d j) (slot d j p.1) (slot d j r.1) (rotation G a b j q) (rotation G a b j s)
  (m e.1 e.2 f.1 f.2 - m e.1 e.2 f.2 f.1) -
  (m e.2 e.1 f.1 f.2 - m e.2 e.1 f.2 f.1)

theorem local_gram (e f : Link d) (j : Fin (4^d)) :
    (∫ x, inner ℝ (shape G a b e j x) (shape G a b f j x) ∂(G.leaf d j).dom.measure) =
    localGram G a b e f j := by
  simp only [shape,inner_sub_left]
  simp only [inner_sub_right]
  rw [integral_sub (Integrable.sub' (integrable _ _ _ _ _) (integrable _ _ _ _ _))
        (Integrable.sub' (integrable _ _ _ _ _) (integrable _ _ _ _ _)),
      integral_sub (integrable _ _ _ _ _) (integrable _ _ _ _ _),
      integral_sub (integrable _ _ _ _ _) (integrable _ _ _ _ _)]
  simp only [integrate,localGram]

theorem gram (e f : Link d) :
    inner ℝ (column G a b e) (column G a b f) = ∑ j, localGram G a b e f j := by
  rw [L2.inner_def,(G.grid d).sum_integral (L2.integrable_inner _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← local_gram]
  apply integral_congr_ae
  filter_upwards [(column_exists G a b e).choose_spec.1 j,
    (column_exists G a b f).choose_spec.1 j] with x he hf
  rw [column,column,he,hf]

end TriangleSimplicity.Edge
