import ShapeAnalysis.Certificates.AffineTriangle
import Intval2Lean.Audit

namespace ShapeAnalysis.AffineCertificate
open FEM
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := ![2,1/8,0]
  y := ![0,2,0]
  valid := by decide +kernel

theorem checked : Triangle.eigenvalue T.frame.triangle 7 ∈
    Set.Icc ((320762143035404155111581169319026868753077/5322418175655900814769937500000000000000 : ℚ) : ℝ) ((1283048572141616620454492818175440937432317/18788452297376396740920250000000000000000 : ℚ) : ℝ) := by
  have h := T.affine_box 7 26 (5002440810494413036319/10000000000000000000000) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [show T.affineLo 26 (5002440810494413036319/10000000000000000000000) = 320762143035404155111581169319026868753077/5322418175655900814769937500000000000000 by decide +kernel,
      show T.affineHi 26 (5002440810494413036319/10000000000000000000000) = 1283048572141616620454492818175440937432317/18788452297376396740920250000000000000000 by decide +kernel] at h
  exact h

#intval2lean_check checked
end ShapeAnalysis.AffineCertificate
