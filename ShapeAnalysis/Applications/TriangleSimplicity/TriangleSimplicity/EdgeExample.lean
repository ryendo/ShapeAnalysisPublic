import TriangleSimplicity.EdgeGrid
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

/-! Coarse estimates at the first comparison of row 147. They overlap. -/
namespace Pilot
open Lattice Verified

def left := corner 500000000000 1447416350291 (by decide)
def right := corner 501710478000 1478742752540 (by decide)

def p : Node 1 := ⟨![2,0,0],by decide +kernel⟩
def q : Node 1 := ⟨![0,2,0],by decide +kernel⟩
def mid : Node 1 := ⟨![1,1,0],by decide +kernel⟩
def edges : Fin 2 → Link 1 := ![(p,mid),(q,mid)]

def trial : Numbering 2 2 where
  node := ![![2,1,1],![1,2,1]]
  interior := by decide +kernel
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

def zero : LDL 2 where
  pivot _ := 0
  weight _ _ := 0
  support _ := ∅

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem lowerOK_right : lowerOK right edges 1 (1/50) (100/27) zero := by
  decide +kernel

theorem third_right : 100/27 ≤ eigenvalue right.frame.triangle 3 := by
  simpa using lower_checked right edges lowerOK_right

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem upperOK_left : check (upperQ left trial 208) zero := by decide +kernel

theorem second_left : eigenvalue left.frame.triangle 2 ≤ 208 := by
  simpa using second left trial zero (by decide +kernel) upperOK_left

theorem endpoints :
    ∃ S T : Triangle, AtApex S (Grid.coord 500000000000)
      (Grid.coord 500000000000 * Grid.coord 1447416350291) ∧
      AtApex T (Grid.coord 501710478000)
      (Grid.coord 501710478000 * Grid.coord 1478742752540) ∧
      eigenvalue S 2 ≤ 208 ∧ 100/27 ≤ eigenvalue T 3 :=
  ⟨left.frame.triangle,right.frame.triangle,corner_apex _ _ _,corner_apex _ _ _,
    second_left,third_right⟩

end Pilot
end TriangleSimplicity.Edge
