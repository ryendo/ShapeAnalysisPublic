import ShapeAnalysis.Schrodinger.WaterFit

/-! Numeric inputs for the water fits. The order and units are those
of Stencil. See scripts/water-fit.py to reconstruct the inputs. -/
noncomputable section
open Set
namespace ShapeAnalysis.Schrodinger.Water.Fit

def plain : Stencil :=
  ⟨0.9584316, 103.68405, 0.0003, 0.06,
   -76389797144928, -76389796970608, -76389796972948, -76389797053681, -76389797054679,
   -76389796839932, -76389796919832, -76389796921155, -76389796843199, -76389796967976⟩

def augmented : Stencil :=
  ⟨0.958, 104, 0.001, 0.25,
   -76399640418899, -76399648935116, -76399628038163, -76399643775349, -76399633966999,
   -76399651771217, -76399643006240, -76399631916186, -76399621062006, -76399638443710⟩

open Stencil

theorem plain_minimum : plain.Positive ∧ plain.θ plain.Y ∈ Ioo 103.6839 103.6840 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;>
    norm_num [θ,Y,det,A,B,C,D,E,F,plain]

theorem augmented_minimum :
    augmented.Positive ∧ augmented.θ augmented.Y ∈ Ioo 104.2886 104.2887 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;>
    norm_num [θ,Y,det,A,B,C,D,E,F,augmented]

theorem augmented_sublevel (x y z : ℝ)
    (he : augmented.Q x y z - augmented.Q augmented.X augmented.Y 0 ≤ 1500000) :
    augmented.θ y ∈ Ioo 104 105 := by
  apply augmented.sublevel augmented_minimum.1 (by norm_num [augmented]) _ _ he
  · norm_num [det,A,B,C,augmented]
  · obtain ⟨hl,hh⟩ := augmented_minimum.2
    constructor <;> linarith

def refined : Stencil :=
  ⟨0.960548, 104.2886, 0.0004, 0.08,
   -76399656631972, -76399656363384, -76399656293379, -76399656480494, -76399656468689,
   -76399656145933, -76399656266180, -76399656207940, -76399656063949, -76399656321302⟩

theorem refined_minimum :
    refined.Positive ∧ refined.θ refined.Y ∈ Ioo 104.2891 104.2892 ∧
    refined.r + refined.a*refined.X ∈ Ioo 0.96057 0.96058 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
    norm_num [θ,X,Y,det,A,B,C,D,E,F,refined]

/-- Unconditional for the stated quadratic fit on the entire chart.
The angle in the conclusion is computed from the two OH vectors. -/
theorem refined_bond {u : ℝ} (hu : 0 < u) :
    (∃ w ∈ shapes, IsMinOn (refined.model u) shapes w) ∧
    ∀ w ∈ shapes, IsMinOn (refined.model u) shapes w →
      w 0 = w 1 ∧ bondAngle w ∈ Ioo 104.2891 104.2892 := by
  obtain ⟨hp,ht,hr⟩ := refined_minimum
  obtain ⟨he,ha⟩ := refined.geometry hp hu (by norm_num [refined]) (by norm_num [refined])
    (lt_trans (by norm_num) hr.1)
    ⟨lt_trans (by norm_num) ht.1,lt_trans ht.2 (by norm_num)⟩
  refine ⟨he,?_⟩
  intro w hw hm
  obtain ⟨hl,hθ⟩ := ha w hw hm
  exact ⟨hl,hθ.symm ▸ ht⟩

theorem refined_sublevel (x y z : ℝ)
    (he : refined.Q x y z - refined.Q refined.X refined.Y 0 ≤ 1500000) :
    refined.θ y ∈ Ioo 104 105 := by
  apply refined.sublevel refined_minimum.1 (by norm_num [refined]) _ _ he
  · norm_num [det,A,B,C,refined]
  · obtain ⟨hl,hh⟩ := refined_minimum.2.1
    constructor <;> linarith

end ShapeAnalysis.Schrodinger.Water.Fit
