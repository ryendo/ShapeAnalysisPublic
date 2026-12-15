import ShapeAnalysis.Numerics.FEM.Bubble
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Continuous functions on the closure and their Dirichlet L² representatives. -/
noncomputable section
open Set Filter Topology MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM
namespace ClosedDomain
variable {d : ℕ} (Ω : EuclideanDomain d)

abbrev Points := ↥(closure (Ω.carrier : Set (Euc d)))

instance compact : CompactSpace (Points Ω) :=
  isCompact_iff_compactSpace.mp Ω.isBounded_carrier.isCompact_closure

open Classical in
private def restrictPoint (x : Euc d) : Points Ω :=
  if h : x ∈ closure (Ω.carrier : Set _) then ⟨x,h⟩
  else ⟨_,subset_closure Ω.nonempty_carrier.choose_spec⟩

private theorem preserves : MeasurePreserving (restrictPoint Ω) Ω.measure
    (Ω.measure.map (restrictPoint Ω)) := by
  classical
  exact ⟨Measurable.dite (f := id) (g := fun _ => ⟨_,subset_closure Ω.nonempty_carrier.choose_spec⟩)
    measurable_id measurable_const isClosed_closure.measurableSet,rfl⟩

def toL2 : C(Points Ω, ℝ) →L[ℝ] EuclideanL2 Ω :=
  (Lp.compMeasurePreservingₗᵢ ℝ (restrictPoint Ω) (preserves Ω)).toContinuousLinearMap.comp
    (ContinuousMap.toLp 2 _ ℝ)

theorem agrees (g : C(Points Ω, ℝ)) (f : Euc d → ℝ) (h : ∀ x : Points Ω, g x = f x) :
    ⇑(toL2 Ω g) =ᵐ[Ω.measure] f := by
  have he := (Lp.coeFn_compMeasurePreserving
    (ContinuousMap.toLp 2 _ ℝ g) (preserves Ω)).trans
    ((preserves Ω).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) _ (𝕜 := ℝ) g))
  refine he.trans ?_
  filter_upwards [ae_inside Ω] with x hx
  rw [Function.comp_apply,h]
  simp [restrictPoint,subset_closure hx]

variable {Ω}

/-- A compactly supported test divided by a positive interior weight extends
continuously across the boundary, even when the weight vanishes there. -/
theorem test_quotient (b : Bubble Ω) (φ : Test Ω) :
    ∃ g : C(Points Ω, ℝ), ∀ x : Points Ω, g x * b.p x = φ x := by
  let q := fun x => φ x / b.p x
  have hc : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ (Ω.carrier : Set _)
    · exact φ.contDiff.continuous.continuousAt.div b.smooth.continuous.continuousAt
        (b.pos x hx).ne'
    have h := notMem_tsupport_iff_eventuallyEq.mp
      (show x ∉ tsupport φ from fun e => hx (φ.tsupport_subset e))
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    simp [q,hy]
  refine ⟨⟨fun x => q x, hc.comp continuous_subtype_val⟩,?_⟩
  intro x
  change φ x / b.p x * b.p x = φ x
  by_cases hx : x.val ∈ (Ω.carrier : Set _)
  · exact div_mul_cancel₀ _ (b.pos x hx).ne'
  have h := notMem_tsupport_iff_eventuallyEq.mp
    (show x.val ∉ tsupport φ from fun e => hx (φ.tsupport_subset e))
  simp [h.eq_of_nhds]

end ClosedDomain
end ShapeAnalysis.FEM
