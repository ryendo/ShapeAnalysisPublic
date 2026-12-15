import ShapeAnalysis.Certificates.MatrixBounds
import Intval2Lean.Audit

namespace ShapeAnalysis.MatrixCertificate
open Verified Intval2Lean FEM FEM.Lattice
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := ![4,1,0]
  y := ![0,4,0]
  valid := by decide +kernel

def E : Numbering 2 3 := enumerate 2
def b : Box := ⟨9748091/1048576, 2437023/262144⟩
def i : Fin 3 := 1
def D : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,1/6,1/6],![0,1,1/7],![0,0,1]]
  pivot := ![1/16,35/576,5/84]
def L : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,19971707/12875490,3837055/2575098],![0,1,217148453418115/233090837753749],![0,0,1]]
  pivot := ![-2145915/16777216,233090837753749/1296089261015040,172641930540875/2932961499461701337088]
def U : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,1664309/1072958,1598773/1072958],![0,1,1507975016227/1618685577717],![0,0,1]]
  pivot := ![536479/4194304,-1618685577717/9000624062464,57746642491/1697314848340180992]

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
