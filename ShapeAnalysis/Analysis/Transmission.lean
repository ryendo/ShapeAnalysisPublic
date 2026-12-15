import ShapeAnalysis.Spectrum.SpecGeo
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! A measurable inclusion, positive conductivities and homogeneous Dirichlet data. -/
open SpectralGeometry SpectralGeometry.Sobolev Set MeasureTheory
noncomputable section
namespace ShapeAnalysis.Transmission
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {d : ℕ} {Ω : EuclideanDomain d}

/-- Ambient integration is already restricted to Ω. -/
structure Inclusion (Ω : EuclideanDomain d) where
  region : Set (Euc d)
  measurable : MeasurableSet region
  inside : region ⊆ Ω.carrier

variable (D : Inclusion Ω)

def cut (u : EuclideanGradL2 Ω) : EuclideanGradL2 Ω :=
  ((Lp.memLp u).indicator D.measurable).toLp _

theorem cut_spec (u : EuclideanGradL2 Ω) :
    ⇑(cut D u) =ᵐ[Ω.measure] D.region.indicator u :=
  MemLp.coeFn_toLp _

theorem cut_mono (D' : Inclusion Ω) (h : D.region ⊆ D'.region) (u : EuclideanGradL2 Ω) :
    ‖cut D u‖ ≤ ‖cut D' u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_spec D u,cut_spec D' u] with x hx hy
  rw [hx,hy]
  by_cases e : x ∈ D.region
  · simp [e,h e]
  · simp [e]

def restrictGrad : EuclideanGradL2 Ω →L[ℝ] EuclideanGradL2 Ω :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := EuclideanGradL2 Ω) (F := EuclideanGradL2 Ω)
    { toFun := cut D
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [cut_spec D (u+v), cut_spec D u, cut_spec D v,
          Lp.coeFn_add u v, Lp.coeFn_add (cut D u) (cut D v)] with x h a b c e
        rw [h,e,Pi.add_apply,a,b]
        by_cases hx : x ∈ D.region
        · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx,c,Pi.add_apply]
        · rw [indicator_of_notMem hx,indicator_of_notMem hx,indicator_of_notMem hx,add_zero]
      map_smul' := by
        intro r u
        apply Lp.ext
        filter_upwards [cut_spec D (r • u), cut_spec D u, Lp.coeFn_smul r u,
          Lp.coeFn_smul r (cut D u)] with x h a b c
        change cut D (r • u) x = (r • cut D u) x
        rw [h,c,Pi.smul_apply,a]
        by_cases hx : x ∈ D.region
        · rw [indicator_of_mem hx,indicator_of_mem hx,b,Pi.smul_apply]
        · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero] } 1 (by
    intro u
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_spec D u] with x h
    change ‖cut D u x‖ ≤ _
    rw [h]
    by_cases hx : x ∈ D.region <;> simp [hx])

variable [S : InteriorSobolevRealization Ω] (α β : ℝ)

def gradient0 (Ω : EuclideanDomain d) [R : InteriorSobolevRealization Ω] :=
  R.grad.comp R.h10ToH1.toContinuousLinearMap

/-- Conductivity α outside, β inside the measurable inclusion. -/
def energy : Form S.H10 :=
  let g := gradient0 Ω
  let t := (restrictGrad D).comp g
  α • squareForm g + (β-α) • squareForm t

theorem energy_diag (u : S.H10) :
    energy D α β u u = α * ‖gradient0 Ω u‖^2 + (β-α) * ‖cut D (gradient0 Ω u)‖^2 := by
  change α * inner ℝ (gradient0 Ω u) (gradient0 Ω u) + (β-α) *
    inner ℝ (cut D (gradient0 Ω u)) (cut D (gradient0 Ω u)) = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem coercive (ha : 0 < α) (hb : 0 < β) : IsCoercive (energy D α β) := by
  obtain ⟨c,hc,h⟩ := Sobolev.poincare Ω
  refine ⟨min α β * c, mul_pos (lt_min ha hb) hc, fun u => ?_⟩
  have ht : c * ‖u‖ * ‖u‖ ≤ ‖gradient0 Ω u‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (h u).trans_eq (S.gradH10_spec u u)
  have hu : ‖cut D (gradient0 Ω u)‖ ≤ ‖gradient0 Ω u‖ :=
    by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [cut_spec D (gradient0 Ω u)] with x hx
      rw [hx]
      by_cases e : x ∈ D.region <;> simp [e]
  rw [energy_diag, mul_assoc (min α β) c, mul_assoc (min α β)]
  refine (mul_le_mul_of_nonneg_left ht (lt_min ha hb).le).trans ?_
  rcases le_total α β with hab|hab
  · rw [min_eq_left hab]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _))
  · rw [min_eq_right hab]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (sub_nonneg.mpr hab)]

theorem solve (ha : 0 < α) (hb : 0 < β) (f : EuclideanL2 Ω) :
    ∃! u : S.H10, ∀ v, energy D α β u v = inner ℝ f (S.toL2H10 v) := by
  let g := (ContinuousLinearMap.adjoint S.toL2H10) f
  let A := (coercive D α β ha hb).continuousLinearEquivOfBilin
  refine ⟨A.symm g,fun v => ?_,fun u hu => ?_⟩
  · rw [← IsCoercive.continuousLinearEquivOfBilin_apply (coercive D α β ha hb)]
    change inner ℝ (A (A.symm g)) v = _
    rw [A.apply_symm_apply]
    exact ContinuousLinearMap.adjoint_inner_left S.toL2H10 _ f
  · apply A.injective
    rw [A.apply_symm_apply]
    exact ((coercive D α β ha hb).unique_continuousLinearEquivOfBilin
      (fun v => (ContinuousLinearMap.adjoint_inner_left S.toL2H10 _ f).trans (hu v).symm)).symm

end ShapeAnalysis.Transmission
