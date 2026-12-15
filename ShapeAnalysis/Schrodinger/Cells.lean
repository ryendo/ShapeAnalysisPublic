import ShapeAnalysis.Schrodinger.WaterSymmetry
import Intval2Lean.Interval

/-! Finite exclusion certificates for the water surface.
Only the sample geometry requires an electronic lower bound. All remaining
cell bounds concern the nuclear positions and use rational endpoints. -/
noncomputable section
open Intval2Lean Set Metric
namespace ShapeAnalysis.Schrodinger.Water

structure Cell where
  sample : Space
  lower : ℚ
  repulsion : Box
  scale : Box
  difference : Box
  product : Box

/-- Arithmetic needed to exclude a cell at trial energy U. -/
abbrev Cell.Check (C : Cell) (U : ℚ) :=
  Box.SubOK ⟨U+1000,U+1000⟩ C.repulsion C.difference ∧
  Box.MulOK C.scale C.difference C.product ∧ C.product.hi < C.lower

def Cell.Contains (C : Cell) (y : Space) :=
  C.repulsion.Holds (system y).repulsion ∧ C.scale.Holds (factor C.sample y)

/-- Sample lower bound, with the shift used by the displacement estimate. -/
def Cell.SampleBound (C : Cell) :=
  C.sample ∈ shapes ∧ ∀ u, Trial spin u →
    (C.lower:ℝ) ≤ energy (system C.sample) u - (system C.sample).repulsion + 1000

theorem Cell.exclude {C : Cell} {U : ℚ} (ok : C.Check U) (hb : C.SampleBound)
    {y : Space} (hy : y ∈ shapes) (hc : C.Contains y) : (U:ℝ) < value y := by
  have hl : (C.lower:ℝ) ≤ shifted C.sample := by
    unfold shifted
    rw [← sub_le_iff_le_add,le_sub_iff_add_le]
    apply (value_spec hb.1).2.2.2
    rintro _ ⟨u,hu,rfl⟩
    linarith [hb.2 u hu]
  have hu : (Box.mk (U+1000) (U+1000)).Holds ((U:ℝ)+1000) := by
    simp [Box.Holds]
  have hs := Box.holds_mul hc.2 (Box.holds_sub hu hc.1 ok.1) ok.2.1
  have hp : (C.product.hi:ℝ) < C.lower := by exact_mod_cast ok.2.2
  by_contra! he
  have h := (div_le_iff₀' (factor_pos C.sample y)).mp (factor_bounds hb.1 hy).1
  have he' : shifted y ≤ (U:ℝ)+1000 - (system y).repulsion := by
    unfold shifted
    linarith
  exact (hl.trans (h.trans ((mul_le_mul_of_nonneg_left he'
    (factor_pos C.sample y).le).trans hs.2))).not_gt hp

/-- The infinite exterior test splits into one dissociation estimate, a
finite set of electronic lower bounds and a geometric covering problem. -/
theorem certify_cells {N : ℕ} {c : Space} {r m ε B : ℝ} {g : Space → Space}
    (hr : 0 ≤ r) (hs : closedBall c r ⊆ shapes)
    (hd : ∀ x ∈ closedBall c r, HasFDerivAt value (innerSL ℝ (g x)) x)
    (C : Curvature g (closedBall c r) m)
    (force : ‖g c‖ ≤ ε) (accuracy : ε / m ≤ 1/2) (center : c 2 = 209/2)
    (U : ℚ) (upper : ∃ u, Trial spin u ∧ energy (system c) u ≤ U)
    (cells : Fin N → Cell) (bounds : ∀ i, (cells i).SampleBound)
    (checks : ∀ i, (cells i).Check U)
    (cover : ∀ y ∈ boundedShapes B, y ∉ closedBall c r → y ∈ separated U →
      ∃ i, (cells i).Contains y)
    (tail : ∀ y ∈ shapes, (B < y 0 ∨ B < y 1) → (U:ℝ) < value y) :
    ∃ z v, GroundGeometry z v ∧ z 2 ∈ Icc 104 105 ∧
      ∀ i, |z i - c i| ≤ ε / m := by
  obtain ⟨u,hu,he⟩ := upper
  have ht : value c ≤ U :=
    (BO.upper _ (value_spec (hs (mem_closedBall_self hr))) hu).trans he
  apply certify hr hs hd C force accuracy center
  intro y hy hball _
  refine ⟨value y,ht.trans_lt ?_,fun v hv => BO.upper _ (value_spec hy) hv⟩
  by_contra! h
  have hB : y 0 ≤ B ∧ y 1 ≤ B := by
    by_contra! h'
    exact h.not_gt (tail y hy (or_iff_not_imp_left.mpr fun hh => h' (le_of_not_gt hh)))
  obtain ⟨i,hi⟩ := cover y ⟨hy,hB⟩ hball (sublevel_separated hy h)
  exact h.not_gt (Cell.exclude (checks i) (bounds i) hy hi)

/-- A second route to the angle uses only energies. It allows multiple
minimizers and needs no spectral gap or differentiability of the surface.
Only geometries with ordered bond lengths enter the numerical hypotheses. -/
theorem angle_from_cover {N : ℕ} {c : Space} {B : ℝ}
    (hc : c ∈ shapes) (U : ℚ) (upper : ∃ u, Trial spin u ∧ energy (system c) u ≤ U)
    (cells : Fin N → Cell) (bounds : ∀ i, (cells i).SampleBound)
    (checks : ∀ i, (cells i).Check U)
    (cover : ∀ y ∈ boundedShapes B, y 0 ≤ y 1 → y 2 ∉ Icc 104 105 → y ∈ separated U →
      ∃ i, (cells i).Contains y)
    (tail : ∀ y ∈ shapes, y 0 ≤ y 1 → B < y 1 → (U:ℝ) < value y) :
    (∃ z ∈ shapes, surface z (value z) ∧ IsMinOn value shapes z) ∧
      ∀ z ∈ shapes, IsMinOn value shapes z → z 2 ∈ Icc 104 105 := by
  obtain ⟨u,hu,he⟩ := upper
  have ht : value c ≤ U := (BO.upper _ (value_spec hc) hu).trans he
  have sub (x : Space) (hx : x ∈ shapes) (h : value x ≤ value c) :
      (x 0 ≤ B ∧ x 1 ≤ B) ∧ x 2 ∈ Icc 104 105 := by
    obtain ⟨y,hy,ho,hv,ha,hm,_⟩ := order_geometry hx
    have hle := hv.trans_le (h.trans ht)
    have hb : y 1 ≤ B := le_of_not_gt fun h' => hle.not_gt (tail y hy ho h')
    rw [max_eq_right ho] at hm
    refine ⟨max_le_iff.mp (hm.symm.trans_le hb),?_⟩
    rw [← ha]
    by_contra h'
    obtain ⟨i,hi⟩ := cover y ⟨hy,ho.trans hb,hb⟩ ho h' (sublevel_separated hy hle)
    exact hle.not_gt (Cell.exclude (checks i) (bounds i) hy hi)
  exact ⟨minimum_of_confinement (B := B) hc (fun x hx h => (sub x hx h).1),
    fun z hz h => (sub z hz (h hc)).2⟩

end ShapeAnalysis.Schrodinger.Water
