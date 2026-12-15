import TriangleSimplicity.Thin
import TriangleSimplicity.Tip

/-! The remaining inputs to the combined theorem. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry MeasureTheory
namespace TriangleSimplicity

theorem second_third (mid : Grid.MiddleInputs)
    (tip : Tip.QuotientInputs) {T x y} (p : Chart T x y) :
    eigenvalue T 2 < eigenvalue T 3 := by
  by_cases hr : RightRegion x y
  · exact ((simple_iff T).mp (simple_right_region p.toAtApex p.height hr)).2
  rcases le_or_gt y 0.0262 with hy|hy
  · exact thin_gap p hy
  rcases lt_or_ge (y/x) 1.73198 with hs|hs
  · linarith only [Grid.middle mid p hy hs]
  · obtain ⟨hpos,hsmall⟩ := near_tip p hs
    have hp := Real.sqrt_pos.mpr hpos
    linarith only [hp, Tip.split tip p hpos hsmall]

/-- Conditional reduction. The two premises remain open. -/
theorem main_of_inputs (mid : Grid.MiddleInputs) (tip : Tip.QuotientInputs) : MainStatement := by
  intro T h
  obtain ⟨U,x,y,p,transport⟩ := normalize_apex T h
  apply (simple_iff T).mpr
  apply transport
  exact ⟨First.gap U,second_third mid tip p⟩

end TriangleSimplicity
