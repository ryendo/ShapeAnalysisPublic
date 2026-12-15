import TriangleSimplicity.Reduction
import TriangleSimplicity.EquiGap

/-! A second route with no sector data and a smaller list of corners. -/
noncomputable section
open Real ShapeAnalysis ShapeAnalysis.Triangle
namespace TriangleSimplicity.Doublet

def retained (r : Grid.Row) : Bool := decide (10000*r.lo < 14780*Grid.D)

theorem reduced_count :
    (Grid.rows.filter retained).length = 147 ∧
    ((Grid.rows.filter retained).map Grid.Row.count).sum = 5154 := by decide +kernel

def Corners : Prop :=
  ∀ r ∈ Grid.rows.filter retained, Grid.RowBounds r.lo r.hi r.count r.first r.code

theorem middle (H : Corners) {T : Triangle} {x y : ℝ} (p : Chart T x y)
    (hy : 0.0262 < y) (hs : y/x < 1.478) :
    eigenvalue T 2 + 0.000740 ≤ eigenvalue T 3 := by
  have hx : 0 < x := by linarith [p.half]
  have e : x * (y/x) = y := mul_div_cancel₀ _ hx.ne'
  have h : Grid.coord Grid.start ≤ y/x := by
    rw [show Grid.coord Grid.start = 0.0262 by norm_num [Grid.coord,Grid.start,Grid.D], le_div_iff₀ hx]
    linarith [p.lt_one]
  refine Grid.covered (by rw [e]; exact p.toAtApex) (by rw [e]; exact p.disk)
    p.half (by rwa [e]) (by linarith) h Grid.checked ?_
  intro r hr hr'
  refine H r (List.mem_filter.mpr ⟨hr,decide_eq_true ?_⟩)
  have he := hr'.trans_lt hs
  rw [Grid.coord,div_lt_iff₀ (by norm_num [Grid.D])] at he
  have hc : 10000*(r.lo:ℝ) < 14780*(Grid.D:ℝ) := by linarith
  exact_mod_cast hc

def Frames : Prop :=
  ∀ (T : Triangle) (x y : ℝ), Chart T x y → 1.478 ≤ y/x →
    Nonempty (Frame T (scale x y) (strain x y))

theorem main_short (mid : Corners) (localData : Frames) :
    MainStatement := by
  intro T h
  obtain ⟨U,x,y,p,transport⟩ := normalize_apex T h
  apply (simple_iff T).mpr
  apply transport
  by_cases hr : RightRegion x y
  · exact (simple_iff U).mp (simple_right_region p.toAtApex p.height hr)
  rcases lt_or_ge (y/x) 1.478 with hs|hs
  · refine ⟨First.gap U,?_⟩
    rcases le_or_gt y 0.0262 with hy|hy
    · exact thin_gap p hy
    linarith only [middle mid p hy hs]
  obtain ⟨hm,hp,hu⟩ := geometry p hs
  obtain ⟨F⟩ := localData U x y p hs
  exact (simple_iff U).mp (F.simple hm hp hu)

end TriangleSimplicity.Doublet

namespace TriangleSimplicity.Equi
open Doublet

theorem main (mid : Corners) (m : Moments) : MainStatement :=
  main_short mid fun _ _ _ c hs => frame m c.toAtApex c.height (geometry c hs).2.1

theorem main_of_corners (mid : Doublet.Corners) : MainStatement := main mid moments

end TriangleSimplicity.Equi
