import ShapeAnalysis.Applications.Pentagon.Count
import ShapeAnalysis.Applications.Pentagon.Data
import ShapeAnalysis.Applications.Pentagon.Projection

/-! The first two ordered Dirichlet levels of the open pentagon. -/
namespace ShapeAnalysis.Pentagon
open Data Verified

def family : Family where
  d := 19
  rule := Data.R
  trials := ![T1.t,T2.t]
  table := ![![⟨P11.m,P11.e,P11.s⟩,⟨P12.m,P12.e,P12.s⟩],
             ![⟨P12.m,P12.e,P12.s⟩,⟨P22.m,P22.e,P22.s⟩]]

theorem valid : family.Valid := by
  refine ⟨correct,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact T1.valid
    · exact T2.valid
  · intro i
    fin_cases i
    · exact T1.degree
    · exact T2.degree
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact ⟨P11.m_ok,P11.e_ok,P11.s_ok⟩
    · exact ⟨P12.m_ok,P12.e_ok,P12.s_ok⟩
    · exact absurd hij (by decide +kernel)
    · exact ⟨P22.m_ok,P22.e_ok,P22.s_ok⟩

private theorem third : ((73/10:ℚ):ℝ) ≤ eigenvalue 3 := by
  convert exterior using 1 <;> norm_num

set_option maxHeartbeats 8000000

theorem first : eigenvalue 1 ∈ Set.Ioo (Level1.lo:ℝ) (Level1.hi:ℝ) := by
  apply Family.enclose valid 1 _ _ (73/10) Level1.L Level1.U third
  · intro i j _
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j _
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel

theorem second : eigenvalue 2 ∈ Set.Ioo (Level2.lo:ℝ) (Level2.hi:ℝ) := by
  apply Family.enclose valid 2 _ _ (73/10) Level2.L Level2.U third
  · intro i j _
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j _
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel

theorem laplacian_bounds :
    eigenvalue 1 ∈ Set.Ioo 2.963671 2.963788 ∧
    eigenvalue 2 ∈ Set.Ioo 6.621099 6.625305 := by
  constructor
  · convert first using 2 <;> norm_num [Level1.lo, Level1.hi]
  · convert second using 2 <;> norm_num [Level2.lo, Level2.hi]

#intval2lean_check laplacian_bounds

end ShapeAnalysis.Pentagon
