import ShapeAnalysis.Certificates.MatrixBounds
import Intval2Lean.Audit

namespace ShapeAnalysis.MatrixCertificate
open Verified Intval2Lean FEM FEM.Lattice
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := ![2,1/1000,0]
  y := ![0,201/100,0]
  valid := by decide +kernel

def E : Numbering 2 3 := enumerate 2
def b : Box := ⟨40060359/1048576, 5007545/131072⟩
def i : Fin 3 := 1
def D : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,1/6,1/6],![0,1,1/7],![0,0,1]]
  pivot := ![1/16,35/576,5/84]
def L : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,30424344543029/13495449844542,30256148758325/13495449844542],![0,1,738392817293430627823082275/743513574366389798865305077],![0,0,1]]
  pivot := ![-2249241640757/5648469196800,743513574366389798865305077/457371796463129013623193600,296620757415525729263308359079877/3149785141658414142084317489751864115200]
def U : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,3803043109963/1686931483074,3782018636875/1686931483074],![0,1,11537387592460088019683875/11617399067650801761371893],![0,0,1]]
  pivot := ![281155247179/706058649600,-11617399067650801761371893/7146435389441722181222400,27610538610083359383691132229/6151923823177368101993655161231769600]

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
