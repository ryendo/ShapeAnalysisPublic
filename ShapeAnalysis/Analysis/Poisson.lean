import ShapeAnalysis.Spectrum.Gap
import ShapeAnalysis.Certificates.Dual
import ShapeAnalysis.Numerics.FEM.Refinement

/-! Poisson solutions in the canonical graph, torsion and exact cell lifts. -/
open SpectralGeometry SpectralGeometry.Sobolev Set MeasureTheory
noncomputable section
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} (Ω : EuclideanDomain d)

def poisson : EuclideanL2 Ω →L[ℝ] zeroGraph Ω :=
  let _ := realization Ω
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  (dirichletProblem Ω).massSolution

theorem poisson_spec (f : EuclideanL2 Ω) (v : zeroGraph Ω) :
    inner ℝ (gradZero Ω (poisson Ω f)) (gradZero Ω v) = inner ℝ f (valueZero Ω v) := by
  let _ := realization Ω
  let _ : HasDirichletCompactEmbedding Ω := ⟨Sobolev.compact_zero Ω⟩
  let _ : HasDirichletPoincare Ω := ⟨Sobolev.poincare Ω⟩
  exact (dirichletProblem Ω).massSolution_spec f v

theorem sharp_poincare (u : zeroGraph Ω) :
    level Ω 1 * ‖valueZero Ω u‖^2 ≤ ‖gradZero Ω u‖^2 := by
  by_cases he : valueZero Ω u = 0
  · rw [he,norm_zero,zero_pow (by decide),mul_zero]
    exact sq_nonneg _
  have h := norm_pos_iff.mpr he
  let c := ‖valueZero Ω u‖⁻¹
  have hc : 0 < c := inv_pos.mpr h
  have hn : ‖valueZero Ω (c • u)‖ = 1 := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg hc.le,inv_mul_cancel₀ h.ne']
  have ht := level_one_le (c • u) hn
  rw [map_smul,norm_smul,Real.norm_of_nonneg hc.le,mul_pow] at ht
  unfold c at ht
  rwa [inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)] at ht

def unitLoad : EuclideanL2 Ω :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1:ℝ)

def torsionFunction := poisson Ω (unitLoad Ω)
def torsion := inner ℝ (unitLoad Ω) (valueZero Ω (torsionFunction Ω))

theorem torsion_energy : torsion Ω = ‖gradZero Ω (torsionFunction Ω)‖^2 := by
  rw [torsion,← poisson_spec,torsionFunction,real_inner_self_eq_norm_sq]

theorem torsion_deficit (u : zeroGraph Ω) :
    torsion Ω - (2 * inner ℝ (unitLoad Ω) (valueZero Ω u) - ‖gradZero Ω u‖^2) =
    ‖gradZero Ω (torsionFunction Ω - u)‖^2 := by
  rw [torsion_energy,map_sub,norm_sub_sq_real,← poisson_spec]
  unfold torsionFunction
  ring

theorem torsion_bound : level Ω 1 * torsion Ω ≤ ‖unitLoad Ω‖^2 := by
  let u := torsionFunction Ω
  have ha : 0 ≤ torsion Ω := (torsion_energy Ω).symm ▸ sq_nonneg _
  rcases ha.eq_or_lt with h|h
  · rw [← h,mul_zero]; exact sq_nonneg _
  apply le_of_mul_le_mul_right _ h
  have hb := pow_le_pow_left₀ ha (real_inner_le_norm (unitLoad Ω) (valueZero Ω u)) 2
  have hc := sharp_poincare Ω u
  rw [mul_pow] at hb
  have he : ‖gradZero Ω u‖^2 = torsion Ω := (torsion_energy Ω).symm
  rw [he] at hc
  linarith only [mul_le_mul_of_nonneg_left hb (level_pos Ω 1).le,
    mul_le_mul_of_nonneg_left hc (sq_nonneg ‖unitLoad Ω‖)]

theorem torsion_volume : level Ω 1 * torsion Ω ≤ Ω.measure.real univ := by
  refine (torsion_bound Ω).trans_eq ?_
  have he : ⇑(unitLoad Ω) =ᵐ[Ω.measure] fun _ => (1:ℝ) := by
    have h : ⇑(unitLoad Ω) =ᵐ[Ω.measure] univ.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    rwa [indicator_univ] at h
  rw [FEM.norm_L2_sq _ he]
  simp

end ShapeAnalysis.SpecGeo

namespace ShapeAnalysis.FEM.Cells
open SpecGeo
variable {Ω : EuclideanDomain 2} {m : ℕ} (S : Cells Ω m)

def lift := (poisson Ω).toLinearMap.comp S.load

/-- The exact Poisson lift has zero flux defect. The price is a nonlocal
basis. This estimate alone gives no error rate for a P1 replacement. -/
theorem lift_error {h : ℝ} (hd : S.Width h) (w : zeroGraph Ω)
    (hw : ∀ z, inner ℝ (gradZero Ω (S.lift z)) (gradZero Ω w) = 0) :
    ‖valueZero Ω w‖^2 ≤ h^2 * ‖gradZero Ω w‖^2 := by
  obtain ⟨p,hp⟩ := S.projection hd
  obtain ⟨hi,he⟩ := hp w
  rw [← poisson_spec] at hi
  have h0 : ‖S.load (p w)‖^2 = 0 := hi.symm.trans (hw (p w))
  rwa [h0, zero_add] at he

/-- The scale-dependent part of the error on every dyadic grid. -/
theorem lift_error_grid (F : Frame) {D : ℝ} (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D)
    (r : ℕ) (w : zeroGraph (Triangle.domain F.triangle))
    (hw : ∀ z, inner ℝ (gradZero _ ((F.grid r).lift z)) (gradZero _ w) = 0) :
    ‖valueZero _ w‖^2 ≤ D^2 / 4^r * ‖gradZero _ w‖^2 := by
  have h := (F.grid r).lift_error (F.grid_width hd r) w hw
  rw [div_pow,← pow_mul,mul_comm r,pow_mul] at h
  norm_num at h
  exact h

end ShapeAnalysis.FEM.Cells
