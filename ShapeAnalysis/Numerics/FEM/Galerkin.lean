import ShapeAnalysis.Analysis.Poisson
import ShapeAnalysis.Numerics.FEM.Projection

/-! Discrete Poisson solutions and a characterization of the projection constant. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.Verified.Conforming
variable {d n : ℕ} {Ω : EuclideanDomain d} {P : Pencil n} (V : Conforming Ω P)

/-- The discrete solution is specified in the same graph as the weak solution. -/
def galerkin : EuclideanL2 Ω →ₗ[ℝ] zeroGraph Ω :=
  V.embed.comp (V.solve.comp ((gradZero Ω).toLinearMap.comp (SpecGeo.poisson Ω).toLinearMap))

theorem residual_orthogonal (g : EuclideanL2 Ω) (z) :
    inner ℝ (gradZero Ω (V.embed z))
      (gradZero Ω (SpecGeo.poisson Ω g - V.galerkin g)) = 0 := by
  rw [map_sub]
  exact V.solve_orthogonal _ z

theorem galerkin_spec (g : EuclideanL2 Ω) (z) :
    inner ℝ (gradZero Ω (V.galerkin g)) (gradZero Ω (V.embed z)) =
      inner ℝ g (valueZero Ω (V.embed z)) := by
  have h := V.residual_orthogonal g z
  rw [real_inner_comm,map_sub,inner_sub_left,SpecGeo.poisson_spec,sub_eq_zero] at h
  exact h.symm

theorem galerkin_unique (g : EuclideanL2 Ω) (z)
    (h : ∀ y, inner ℝ (gradZero Ω (V.embed z)) (gradZero Ω (V.embed y)) =
      inner ℝ g (valueZero Ω (V.embed y))) :
    V.embed z = V.galerkin g := by
  let q := V.solve (gradZero Ω (SpecGeo.poisson Ω g))
  have he := (h (z-q)).trans (V.galerkin_spec g (z-q)).symm
  have hz : V.embed q = V.galerkin g := rfl
  rw [← sub_eq_zero,← inner_sub_left,map_sub,hz,map_sub,real_inner_self_eq_norm_sq,
    sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at he
  exact SpecGeo.grad_injective Ω he

theorem energy_identity (g : EuclideanL2 Ω) :
    ‖gradZero Ω (SpecGeo.poisson Ω g - V.galerkin g)‖^2 =
      inner ℝ g (valueZero Ω (SpecGeo.poisson Ω g - V.galerkin g)) := by
  have h : inner ℝ (gradZero Ω (V.galerkin g))
      (gradZero Ω (SpecGeo.poisson Ω g - V.galerkin g)) = 0 :=
    V.residual_orthogonal g (V.solve (gradZero Ω (SpecGeo.poisson Ω g)))
  rw [← real_inner_self_eq_norm_sq,← SpecGeo.poisson_spec]
  conv_lhs => lhs; rw [map_sub]
  rw [inner_sub_left,h,sub_zero]

theorem poisson_errors {C : ℝ} (hc : 0 ≤ C) (h : V.ErrorBound C) (g : EuclideanL2 Ω) :
    ‖gradZero Ω (SpecGeo.poisson Ω g - V.galerkin g)‖ ≤ C * ‖g‖ ∧
    ‖valueZero Ω (SpecGeo.poisson Ω g - V.galerkin g)‖ ≤ C^2 * ‖g‖ := by
  let w := SpecGeo.poisson Ω g - V.galerkin g
  have hv := h w (V.residual_orthogonal g)
  have he : ‖gradZero Ω w‖ ≤ C * ‖g‖ := by
    rcases (norm_nonneg (gradZero Ω w)).eq_or_lt with hz|hz
    · exact hz.symm.trans_le (mul_nonneg hc (norm_nonneg _))
    apply le_of_mul_le_mul_right _ hz
    rw [← sq]
    refine (V.energy_identity g).trans_le ((real_inner_le_norm _ _).trans ?_)
    rw [mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  refine ⟨he,hv.trans ?_⟩
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hc

/-- Continuous and discrete inverse Dirichlet operators acting on L². -/
def inverseDirichlet (Ω : EuclideanDomain d) :=
  (valueZero Ω).comp (SpecGeo.poisson Ω)

def discreteInverse : EuclideanL2 Ω →L[ℝ] EuclideanL2 Ω := by
  have hp := SpecGeo.level_pos Ω 1
  let C := (Real.sqrt (SpecGeo.level Ω 1))⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  have h : V.ErrorBound C := by
    intro w _
    have he := SpecGeo.sharp_poincare Ω w
    rw [inv_mul_eq_div,le_div_iff₀ (Real.sqrt_pos.mpr hp)]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rwa [mul_pow,Real.sq_sqrt hp.le,mul_comm]
  refine LinearMap.mkContinuous ((valueZero Ω).toLinearMap.comp V.galerkin)
    (‖inverseDirichlet Ω‖ + C^2) (fun g => ?_)
  have he := (V.poisson_errors hc h g).2
  rw [map_sub,norm_sub_rev] at he
  change ‖valueZero Ω (V.galerkin g)‖ ≤ _
  rw [add_mul]
  exact (norm_le_norm_add_norm_sub' _ (inverseDirichlet Ω g)).trans
    (add_le_add ((inverseDirichlet Ω).le_opNorm g) he)

theorem inverse_difference (g : EuclideanL2 Ω) :
    (inverseDirichlet Ω - V.discreteInverse) g =
      valueZero Ω (SpecGeo.poisson Ω g - V.galerkin g) := by
  rw [map_sub]
  rfl

/-- The best squared projection constant is exactly the operator norm of
the difference of the inverse operators. -/
theorem error_iff_opNorm {C : ℝ} (hc : 0 ≤ C) :
    V.ErrorBound C ↔ ‖inverseDirichlet Ω - V.discreteInverse‖ ≤ C^2 := by
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg C)
    intro g
    rw [inverse_difference]
    exact (V.poisson_errors hc h g).2
  intro h w hw
  let g := valueZero Ω w
  let p := gradZero Ω w
  let u := SpecGeo.poisson Ω g - V.galerkin g
  have hv : ‖valueZero Ω u‖ ≤ C^2 * ‖g‖ := by
    rw [← V.inverse_difference g]
    exact ((inverseDirichlet Ω - V.discreteInverse).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have he : ‖gradZero Ω u‖ ≤ C * ‖g‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
    refine (V.energy_identity g).trans_le ((real_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg g)).trans_eq (by ring)
  have ho : inner ℝ (gradZero Ω (V.galerkin g)) p = 0 :=
    hw (V.solve (gradZero Ω (SpecGeo.poisson Ω g)))
  have ha := (real_inner_le_norm (gradZero Ω u) p).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  unfold u at ha
  rw [map_sub,inner_sub_left,ho,sub_zero] at ha
  have hb : inner ℝ (gradZero Ω (SpecGeo.poisson Ω g)) p = ‖g‖^2 :=
    (SpecGeo.poisson_spec Ω g w).trans (real_inner_self_eq_norm_sq _)
  rw [hb,sq,mul_comm C,mul_assoc] at ha
  rcases (norm_nonneg g).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (mul_nonneg hc (norm_nonneg _))
  exact le_of_mul_le_mul_left ha hz

end ShapeAnalysis.Verified.Conforming
