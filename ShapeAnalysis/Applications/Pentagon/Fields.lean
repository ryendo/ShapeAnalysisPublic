import ShapeAnalysis.Applications.Pentagon.Integration

/-! A polynomial trial gives a Dirichlet function and a flux with prescribed
weak divergence. All equalities are in the physical coordinates. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open scoped ContDiff
namespace ShapeAnalysis.Pentagon.Trial

variable (t : Trial)
def field (z : Plane) := point (val t.h z) (val t.k z)

theorem mem : MemLp t.field 2 Ω.measure := by
  have hc : Continuous t.field := by
    change Continuous ((WithLp.toLp 2) ∘ (fun z => ![val t.h z, val t.k z]))
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (vs t.h).continuous
    · exact (vs t.k).continuous
  obtain ⟨C,hC⟩ := Ω.isBounded_carrier.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C
    ((ae_inside Ω).mono fun x hx => hC x (subset_closure hx))

def flux : EuclideanGradL2 Ω := t.mem.toLp _
theorem flux_ae : ⇑t.flux =ᵐ[Ω.measure] t.field := t.mem.coeFn_toLp

local notation "M" => valueZero Ω
local notation "D" => gradZero Ω

theorem realize (ht : t.Valid) :
    ∃ x : zeroGraph Ω, ⇑(M x) =ᵐ[Ω.measure] val t.f ∧
      ∀ y : zeroGraph Ω, 16 * inner ℝ (D x) (D y) =
        ∫ z, val t.g z * M y z ∂Ω.measure := by
  obtain ⟨x,hx,hg⟩ := bubble.realization (vs t.q)
  rw [← t.trace ht] at hx hg
  obtain ⟨g,he⟩ := continuous_load Ω ((vs t.g).continuous.div_const 16)
  have hl : ⇑g =ᵐ[Ω.measure] fun z => -lap (val t.f) z := by
    filter_upwards [he] with z hz
    change g z = val t.g z / 16 at hz
    rw [hz,t.laplacian ht]
    ring
  refine ⟨x,hx,fun y => ?_⟩
  rw [smooth_poisson (vs t.f) hg hl,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  change g z = val t.g z / 16 at hz
  rw [Real.inner_apply,hz]
  ring

theorem weak (ht : t.Valid) (x : zeroGraph Ω) (hx : ⇑(M x) =ᵐ[Ω.measure] val t.f)
    (w : zeroGraph Ω) : inner ℝ t.flux (D w) = inner ℝ (M x) (M w) := by
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun v => inner ℝ t.flux (D v) = inner ℝ (M x) (M v)) w ?_ ?_
  · exact isClosed_eq (continuous_const.inner (gradZero Ω).continuous)
      (continuous_const.inner (valueZero Ω).continuous)
  intro φ
  change inner ℝ t.flux (gradTest Ω φ) = inner ℝ (M x) (valTest Ω φ)
  let c : Fin 2 → Plane → ℝ := ![val t.h,val t.k]
  have hs (i) : ContDiff ℝ ∞ (c i) := by fin_cases i; exact vs _; exact vs _
  let a (i : Fin 2) (z : Plane) := c i z * dd i φ z
  let b (i : Fin 2) (z : Plane) := dd i (c i) z * φ z
  have ha (i) : Integrable (a i) Ω.measure :=
    int_cont Ω ((hs i).continuous.mul (smooth_dd φ.contDiff i).continuous)
  have hb (i) : Integrable (b i) Ω.measure :=
    int_cont Ω ((smooth_dd (hs i) i).continuous.mul φ.contDiff.continuous)
  have h (i) : (∫ z, a i z ∂Ω.measure) = -(∫ z, b i z ∂Ω.measure) :=
    ibp_plane (axis i) (hs i) φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [L2.inner_def,L2.inner_def]
  trans ∫ z, a 0 z + a 1 z ∂Ω.measure
  · apply integral_congr_ae
    filter_upwards [t.flux_ae,Tent.grad_ae φ] with z hz hy
    have hp (p : Plane →L[ℝ] ℝ) (i) : (InnerProductSpace.toDual ℝ Plane).symm p i = p (axis i) := by
      rw [← InnerProductSpace.toDual_symm_apply]
      unfold axis
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hz,hy,PiLp.inner_apply,Fin.sum_univ_two]
    simp only [Real.inner_apply,hp,a,dd]
    rfl
  rw [integral_add (ha 0) (ha 1),h,h,← neg_add,← integral_add (hb 0) (hb 1),← integral_neg]
  apply integral_congr_ae
  filter_upwards [hx,valTest_ae Ω φ] with z hz hy
  rw [hz,hy,Real.inner_apply]
  change -(dd 0 (val t.h) z * φ z + dd 1 (val t.k) z * φ z) = _
  rw [← add_mul,t.div ht]
  ring

theorem inner_flux (u : Trial) :
    inner ℝ t.flux u.flux = (∫ z, val t.h z * val u.h z ∂Ω.measure) +
      ∫ z, val t.k z * val u.k z ∂Ω.measure := by
  rw [L2.inner_def,← integral_add (f := fun z => val t.h z * val u.h z) (g := fun z => val t.k z * val u.k z)
    (int_cont Ω ((vs t.h).continuous.mul (vs u.h).continuous))
    (int_cont Ω ((vs t.k).continuous.mul (vs u.k).continuous))]
  apply integral_congr_ae
  filter_upwards [t.flux_ae,u.flux_ae] with z ht hu
  rw [ht,hu,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
  rfl

end ShapeAnalysis.Pentagon.Trial
