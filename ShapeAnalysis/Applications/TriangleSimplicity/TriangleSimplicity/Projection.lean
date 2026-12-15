import TriangleSimplicity.Spectrum

/-! Pointwise correction of Part II, Appendix, Lemma 5.1. -/
noncomputable section
namespace TriangleSimplicity
open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The minimum over the unit sphere of the approximating subspace.
When the projection vanishes, every unit vector gives the minimum. -/
theorem sphere_distance (E : Submodule ℝ H) (x p : H) (hx : ‖x‖ = 1)
    (hp : p ∈ E) (orth : ∀ v ∈ E, inner ℝ (x-p) v = 0)
    (nonempty : ∃ v ∈ E, ‖v‖ = 1) :
    IsLeast {d : ℝ | ∃ v ∈ E, ‖v‖ = 1 ∧ d = ‖x-v‖^2}
      (2 - 2 * Real.sqrt (1 - ‖x-p‖^2)) := by
  have swap (v) (h : v ∈ E) : inner ℝ x v = inner ℝ p v := by
    exact sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans (orth v h))
  have e : 1 - ‖x-p‖^2 = ‖p‖^2 := by
    rw [norm_sub_sq_real,hx,swap p hp,real_inner_self_eq_norm_sq]
    ring
  rw [e,Real.sqrt_sq (norm_nonneg _)]
  constructor
  · by_cases hz : p = 0
    · obtain ⟨v,hv,hu⟩ := nonempty
      refine ⟨v,hv,hu,?_⟩
      rw [norm_sub_sq_real,hx,hu,swap v hv,hz,norm_zero,inner_zero_left]
      ring
    · let v := ‖p‖⁻¹ • p
      have hv : v ∈ E := E.smul_mem _ hp
      have hpos := norm_pos_iff.mpr hz
      have hu : ‖v‖ = 1 := by
        unfold v; rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne']
      refine ⟨v,hv,hu,?_⟩
      rw [norm_sub_sq_real,hx,hu,swap v hv]
      unfold v
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp; ring
  · rintro _ ⟨v,hv,hu,rfl⟩
    rw [norm_sub_sq_real,hx,hu,swap v hv]
    have he := norm_inner_le_norm p v (𝕜 := ℝ)
    rw [Real.norm_eq_abs] at he
    have he := (le_abs_self _).trans he
    rw [hu] at he
    linarith

end TriangleSimplicity

namespace TriangleSimplicity
open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared minima as the unit vector in the source subspace varies. -/
def squaredMinima (E : Submodule ℝ H) (K : Set H) : Set ℝ :=
  {r | ∃ x ∈ E, ‖x‖ = 1 ∧ IsLeast {d : ℝ | ∃ v ∈ K, d = ‖x-v‖^2} r}

private theorem nearest (F : Submodule ℝ H) [F.HasOrthogonalProjection] (x : H) :
    IsLeast {d : ℝ | ∃ v ∈ F, d = ‖x-v‖^2} (‖x-F.starProjection x‖^2) := by
  refine ⟨⟨F.starProjection x, (F.orthogonalProjectionOnto x).property, rfl⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩ (⟨v,hv⟩ : F)

/-- Part II, equation (41). Both max-min distances are attained. The same
source vector works for both. No transversality is needed. -/
theorem directed_distance (E F : Submodule ℝ H)
    [FiniteDimensional ℝ E] [Nontrivial E] [F.HasOrthogonalProjection] [Nontrivial F] :
    ∃ D : ℝ, IsGreatest (squaredMinima E F) D ∧
      IsGreatest (squaredMinima E {v | v ∈ F ∧ ‖v‖ = 1}) (2-2*Real.sqrt (1-D)) := by
  let g : E → ℝ := fun x => ‖(x:H)-F.starProjection x‖^2
  have hg : Continuous g := by unfold g; fun_prop
  have hE : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hE hg.continuousOn
  have hx' : ‖(x:H)‖ = 1 := by simpa [Metric.mem_sphere] using hx
  obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0:F))).mpr (show (0:ℝ) ≤ 1 by norm_num)
  have units (u : H) (hu : ‖u‖ = 1) :=
    sphere_distance F u (F.starProjection u) hu (F.orthogonalProjectionOnto u).property
      ((F.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal u))
      ⟨v,v.property,by simpa [Metric.mem_sphere] using hv⟩
  have maxg (y : H) (hy : y ∈ E) (hu : ‖y‖ = 1) :
      ‖y-F.starProjection y‖^2 ≤ g x :=
    hm (a := (⟨y,hy⟩ : E)) (by simpa [Metric.mem_sphere] using hu)
  refine ⟨g x, ⟨⟨x,x.property,hx',nearest F x⟩,?_⟩,⟨⟨x,x.property,hx',?_⟩,?_⟩⟩
  · rintro _ ⟨y,hy,hu,hmin⟩
    rw [hmin.unique (nearest F y)]
    exact maxg y hy hu
  · simpa only [mem_ofPred_eq, and_assoc] using units x hx'
  · rintro r ⟨y,hy,hu,hmin⟩
    simp only [mem_ofPred_eq, and_assoc] at hmin
    rw [hmin.unique (units y hu)]
    linarith only [Real.sqrt_le_sqrt (sub_le_sub_left (maxg y hy hu) 1)]

end TriangleSimplicity
