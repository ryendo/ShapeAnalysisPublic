import ShapeAnalysis.Analysis.TriangleTransport
import ShapeAnalysis.Certificates.P1Rate

/-! A dense Poisson core with squared Hessian constant one on every planar triangle. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
namespace Reference.Chart
variable {Ω : EuclideanDomain 2} (e : Plane ≃ᴬ[ℝ] Plane)
  (he : e ⁻¹' (domain.carrier : Set Plane) = (Ω.carrier : Set Plane))

def bubble : Bubble Ω where
  p := Sine.p ∘ e
  smooth := smooth_comp e Sine.mode.smooth
  pos x hx := Sine.pos (e x) (show x ∈ e ⁻¹' (domain.carrier : Set Plane) by rwa [he])
  boundary x hx := by
    apply Sine.boundary
    change x ∈ e.toHomeomorph ⁻¹' frontier (domain.carrier : Set Plane)
    rw [Homeomorph.preimage_frontier]
    change x ∈ frontier (e ⁻¹' (domain.carrier : Set Plane))
    rwa [he]

include he

theorem realize {f : Plane → ℝ} (hf : Core f) :
    ∃ u : zeroGraph Ω, ⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (f ∘ e) x) := by
  obtain ⟨q,hq,rfl⟩ := hf
  obtain ⟨u,_,hu⟩ := (bubble e he).realization (smooth_comp e hq)
  exact ⟨u,hu⟩

theorem boundary {f : Plane → ℝ} (hf : Core f) (x)
    (hx : x ∈ frontier (Ω.carrier : Set Plane)) : (f ∘ e) x = 0 := by
  obtain ⟨q,_,rfl⟩ := hf
  change (bubble e he).p x * q (e x) = _
  rw [(bubble e he).boundary x hx,zero_mul]

end Reference.Chart
namespace Frame
open Reference Reference.Chart
variable (F : Frame)

/-- The transported loads have genuine zero-trace Poisson solutions on
the physical triangle. The estimate is independent of the chart. -/
theorem chart_regular (e : Plane ≃ᴬ[ℝ] Plane)
    (he : e ⁻¹' (domain.carrier : Set Plane) = (F.dom.carrier : Set Plane)) :
    ((coefficients e).loads F.dom e : Set (EuclideanL2 F.dom)) ⊆ F.regularLoads 1 := by
  rintro g ⟨f,hf,hg⟩
  have hc := smooth_comp e hf.smooth
  have hl : ⇑g =ᵐ[F.dom.measure] fun x => -lap (f ∘ e) x := by
    filter_upwards [hg] with x hx
    rw [hx,lap_comp e hf.smooth]
    rfl
  obtain ⟨u,hu⟩ := Chart.realize e he hf
  refine ⟨f ∘ e,hc,?_,?_,?_⟩
  · intro x hx ho
    apply Chart.boundary e he hf
    refine ⟨?_,fun h => ho (interior_subset h)⟩
    change x ∈ closure (interior F.hull)
    rw [Frame.hull,(convex_convexHull ℝ (range F.vertex)).closure_interior_eq_closure_of_nonempty_interior
      F.triangle.region_nonempty]
    exact subset_closure hx
  · rw [smooth_poisson_eq hc hu hl]
    exact hu
  · rw [one_mul,load_norm hl]
    simp only [neg_sq]
    exact curvature_integral hc (hdet_zero_comp e he hf)

/-- The family with squared Hessian bound one is dense in the mass space.
This does not assert smoothness up to the corners for every load. -/
theorem regularLoads_dense : Dense (F.regularLoads 1) := by
  obtain ⟨e,he⟩ := exists_chart F
  exact (transport_dense e he _ (definite e)).mono (F.chart_regular e he)

end Frame
end ShapeAnalysis.FEM
