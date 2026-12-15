import ShapeAnalysis.Applications.ReferenceTriangle.SineSpectrum
import ShapeAnalysis.Applications.RightTriangles.RightTriangles
import ShapeAnalysis.Inverse.Inverse

/-! Transport exact spectral bands to shape cells and bound the scales
compatible with a single indexed observation. -/
noncomputable section
open Set Real SpectralGeometry
namespace ShapeAnalysis.FEM
open Reference

theorem Reference.ratios : Triangle.ratios frame.triangle = (2,13/5) := by
  rw [Triangle.ratios,Sine.exact_first,Sine.exact_second,Sine.exact_third]
  have h := pi_pos
  ext <;> field_simp
  norm_num

namespace RightTriangles
variable {a b : ℝ} {s : Scales}

/-- Uniform enclosures for the same index on an entire shape cell. -/
theorem bands (i : SpectralIndex) (ha : 0 < a) (hab : a ≤ b) :
    let r := (SineCount.radiusSq i.val : ℝ)*π^2/9
    EnclosesOn (cell a b) (fun s => Triangle.eigenvalue (shape s) i) (r/b^2) (r/a^2) :=
  transport ⟨(Sine.exact_level _).ge,(Sine.exact_level _).le⟩ ha hab

/-- The squared effective dilation inferred from a single numbered
observation lies between the two squared axis scales. -/
theorem inferred_scale (i : SpectralIndex) (ha : 0 < a) (hab : a ≤ b) (hs : s ∈ cell a b) :
    ((SineCount.radiusSq i.val : ℝ)*π^2/9) / Triangle.eigenvalue (shape s) i ∈
      Icc (a^2) (b^2) := by
  have hp := Triangle.eigenvalue_pos (shape s) i
  obtain ⟨hl,hu⟩ := bands i ha hab hs
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,mul_comm (a^2), mul_comm (b^2)]
  exact ⟨(le_div_iff₀ (sq_pos_of_pos ha)).mp hu,
    (div_le_iff₀ (sq_pos_of_pos (ha.trans_le hab))).mp hl⟩

/-- A strict comparison can involve different triangles in the same cell. -/
theorem separate_bands {i j : SpectralIndex} {r t : ℝ}
    (hi : Triangle.eigenvalue frame.triangle i = r*π^2/9)
    (hj : Triangle.eigenvalue frame.triangle j = t*π^2/9)
    (ha : 0 < a) (hab : a ≤ b) (gap : r*b^2 < t*a^2)
    {s' : Scales} (hs : s ∈ cell a b) (hs' : s' ∈ cell a b) :
    Triangle.eigenvalue (shape s) i < Triangle.eigenvalue (shape s') j := by
  refine (transport ⟨hi.ge,hi.le⟩ ha hab hs).2.trans_lt (lt_of_lt_of_le ?_
    (transport ⟨hj.ge,hj.le⟩ ha hab hs').1)
  rw [div_lt_div_iff₀ (sq_pos_of_pos ha) (sq_pos_of_pos (ha.trans_le hab))]
  linarith only [mul_lt_mul_of_pos_right gap (sq_pos_of_pos pi_pos)]

/-- A distortion threshold separating the first three levels, including
the gap above the third. This statement holds uniformly over the cell. -/
theorem low_gaps (ha : 0 < a) (hab : a ≤ b) (gap : 10*b^2 < 13*a^2)
    {s' : Scales} (hs : s ∈ cell a b) (hs' : s' ∈ cell a b) :
    Triangle.eigenvalue (shape s) 1 < Triangle.eigenvalue (shape s') 2 ∧
    Triangle.eigenvalue (shape s) 2 < Triangle.eigenvalue (shape s') 3 ∧
    Triangle.eigenvalue (shape s) 3 < Triangle.eigenvalue (shape s') 4 := by
  exact ⟨separate_bands Sine.exact_first Sine.exact_second ha hab
    (by linarith [sq_pos_of_pos ha]) hs hs',
    separate_bands Sine.exact_second Sine.exact_third ha hab gap hs hs',
    separate_bands Sine.exact_third Sine.exact_fourth ha hab (by linarith [sq_pos_of_pos ha]) hs hs'⟩

end RightTriangles
end ShapeAnalysis.FEM
