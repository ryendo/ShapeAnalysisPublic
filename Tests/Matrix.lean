import ShapeAnalysis.Certificates.MatrixBounds
import Intval2Lean.Audit

namespace ShapeAnalysis.MatrixCertificate
open Verified Intval2Lean FEM FEM.Lattice
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := ![0,3/2,1/4]
  y := ![0,0,2]
  valid := by decide +kernel

def E : Numbering 2 3 := enumerate 2
def b : Box := ⟨26913463/524288, 53826927/1048576⟩
def i : Fin 3 := 1
def D : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,1/6,1/6],![0,1,1/7],![0,0,1]]
  pivot := ![1/16,35/576,5/84]
def L : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,143654949/85983454,93323301/85983454],![0,1,-4174885456714429/13243590010422485],![0,0,1]]
  pivot := ![-42991727/75497472,13243590010422485/12983066821656576,4989113934617479/83321463832612605788160]
def U : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,287309901/171966926,186646605/171966926],![0,1,-16699548281893837/52974355574740325],![0,0,1]]
  pivot := ![85983463/150994944,-52974355574740325/51932272722444288,83109071362760081/666571654453666932326400]

private theorem entries : ∀ j k,
    T.stiffness E k j = T.stiffness E j k ∧
    RatTriangle.mass E j k = D.entry j k ∧
    T.stiffness E j k - b.lo * RatTriangle.mass E j k = L.entry j k ∧
    b.hi * RatTriangle.mass E j k - T.stiffness E j k = U.entry j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> decide +kernel

theorem checked :
    Indexed.RankedEigenvalue (Quad.realFactor (T.stiffness E))
      (Quad.realFactor (RatTriangle.mass E)) i b :=
  matrixBounds (T.stiffness E) (RatTriangle.mass E) i b D L U
    (fun j k => (entries j k).1) (fun j k => (entries j k).2.1) (by decide +kernel)
    (fun j k => (entries j k).2.2.1) (fun j k => (entries j k).2.2.2)
    (by decide +kernel) (by decide +kernel)

#intval2lean_check checked
end ShapeAnalysis.MatrixCertificate
