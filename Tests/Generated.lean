import ShapeAnalysis.Certificates.AffineTriangle
import ShapeAnalysis.Certificates.TriangleRate
import ShapeAnalysis.Spectrum.Strip
import Intval2Lean.Audit

namespace ShapeAnalysis.Generated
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
def L : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,143654949/85983454,93323301/85983454],![0,1,-4174885456714429/13243590010422485],![0,0,1]]
  pivot := ![-42991727/75497472,13243590010422485/12983066821656576,4989113934617479/83321463832612605788160]
def U : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,287309901/171966926,186646605/171966926],![0,1,-16699548281893837/52974355574740325],![0,0,1]]
  pivot := ![85983463/150994944,-52974355574740325/51932272722444288,83109071362760081/666571654453666932326400]
theorem ritz :
    Indexed.RankedEigenvalue (T.frame.p1Pencil E).A (T.frame.p1Pencil E).B i b ∧
    Triangle.eigenvalue T.frame.triangle 2 ∈
      Set.Icc ((2511652212703232/4112938287507527 : ℚ) : ℝ) (b.hi : ℝ) := by
  have el : ∀ j k, T.stiffness E j k - b.lo * RatTriangle.mass E j k = L.entry j k := by
    intro j k
    fin_cases j <;> fin_cases k <;> decide +kernel
  have eu : ∀ j k, b.hi * RatTriangle.mass E j k - T.stiffness E j k = U.entry j k := by
    intro j k
    fin_cases j <;> fin_cases k <;> decide +kernel
  have h := T.certify E 0 8 (89/16) i b L U
    (by intro j k; fin_cases j <;> fin_cases k <;> decide +kernel)
    (by decide +kernel) el eu (by decide +kernel) (by decide +kernel)
  rw [show T.lower 0 8 (89/16) b.lo = 2511652212703232/4112938287507527 by decide +kernel] at h
  exact h

theorem rate :
    Triangle.eigenvalue T.frame.triangle 2 ∈
      Set.Icc ((2645701066752/20303785947737 : ℚ) : ℝ) (b.hi : ℝ) := by
  have h := T.certified_rate (E := E) (enumerate_full 2) (D := 89/16)
    (by intro j k; fin_cases j <;> fin_cases k <;> decide +kernel)
    i b (by decide +kernel) ritz.1
  rw [show T.rateLower 2 (89/16) b.lo = 2645701066752/20303785947737 by decide +kernel] at h
  exact h

theorem checked :
    Indexed.RankedEigenvalue (T.frame.p1Pencil E).A (T.frame.p1Pencil E).B i b ∧
    Triangle.eigenvalue T.frame.triangle 2 ∈
      Set.Icc ((24674011002723396547044705332232836057929/2143874576468148084385025000000000000000 : ℚ) : ℝ) ((53826927/1048576 : ℚ) : ℝ) := by
  have ha := T.affine_box 2 10 (37629983058725923375401/5000000000000000000000) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hs := T.strip_bound 0 2
  rw [show T.affineLo 10 (37629983058725923375401/5000000000000000000000) = 24674011002723396547044705332232836057929/2143874576468148084385025000000000000000 by decide +kernel,
      show T.affineHi 10 (37629983058725923375401/5000000000000000000000) = 98696044010893586188807139859649302879409/1049501694127407662459900000000000000000 by decide +kernel] at ha
  rw [show T.stripRat 0 = 2195986979242382292686978774568722409155681/360000000000000000000000000000000000000000 by decide +kernel] at hs
  exact ⟨ritz.1,ha.1,ritz.2.2⟩

#intval2lean_check rate
#intval2lean_check checked
end ShapeAnalysis.Generated
