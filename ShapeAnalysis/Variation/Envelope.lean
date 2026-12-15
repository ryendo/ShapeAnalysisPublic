import ShapeAnalysis.Spectrum.Gap

/-! Ground-level differentiability for anisotropic energy perturbations.
No perturbed eigenfunction, differentiability or attainment is assumed. -/
open SpectralGeometry SpectralGeometry.Sobolev Filter Topology Set
noncomputable section
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} {Ω : EuclideanDomain d} {u : zeroGraph Ω}

def slopeEnergy (B : Form (EuclideanGradL2 Ω)) (x : zeroGraph Ω) :=
  B (gradZero Ω x) (gradZero Ω x)

def perturbed (B : Form (EuclideanGradL2 Ω)) (t : ℝ) : ℝ :=
  sInf {r | ∃ x : zeroGraph Ω, ‖valueZero Ω x‖ = 1 ∧
    r = ‖gradZero Ω x‖^2 + t * slopeEnergy B x}

private theorem bound_energy (B : Form (EuclideanGradL2 Ω)) (x : zeroGraph Ω) :
    |slopeEnergy B x| ≤ ‖B‖ * ‖gradZero Ω x‖^2 := by
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact B.le_opNorm₂ _ _

variable (hu : GroundState Ω u) (gap : level Ω 1 < level Ω 2)
  (B : Form (EuclideanGradL2 Ω))
include hu gap

private theorem near_energy (x : zeroGraph Ω) (hx : ‖valueZero Ω x‖ = 1)
    (hs : 0 ≤ inner ℝ (valueZero Ω u) (valueZero Ω x))
    (he : ‖gradZero Ω x‖^2 < level Ω 2) :
    (slopeEnergy B u - slopeEnergy B x)^2 ≤
      (‖B‖ * (2 * Real.sqrt (level Ω 2)))^2 *
        (1 + 2 * level Ω 2 / (level Ω 2 - level Ω 1)) *
        (‖gradZero Ω x‖^2 - level Ω 1) := by
  have h := (hu.error x hx le_rfl le_rfl le_rfl he hs).2
  rw [map_sub] at h
  have hv := form_error B (gradZero Ω u) (gradZero Ω x)
  have ha : ‖gradZero Ω u‖ + ‖gradZero Ω x‖ ≤ 2 * Real.sqrt (level Ω 2) := by
    rw [two_mul]
    exact add_le_add (Real.le_sqrt_of_sq_le (hu.energy.le.trans gap.le))
      (Real.le_sqrt_of_sq_le he.le)
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (norm_nonneg B))
    (norm_nonneg (gradZero Ω u - gradZero Ω x))
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hv.trans hn) 2
  rw [sq_abs,mul_pow] at hb
  rw [mul_assoc _ (1+_)]
  refine hb.trans (mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg _))
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.le (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg (sub_nonneg.mpr (level_one_le x hx)) (sub_nonneg.mpr gap.le))
  exact le_trans (add_le_add le_rfl hc) (le_of_eq (by ring))

private theorem energy_control (x : zeroGraph Ω) (hx : ‖valueZero Ω x‖ = 1)
    (he : ‖gradZero Ω x‖^2 < level Ω 2) :
    (slopeEnergy B u - slopeEnergy B x)^2 ≤
      (‖B‖ * (2 * Real.sqrt (level Ω 2)))^2 *
        (1 + 2 * level Ω 2 / (level Ω 2 - level Ω 1)) *
        (‖gradZero Ω x‖^2 - level Ω 1) := by
  rcases le_total 0 (inner ℝ (valueZero Ω u) (valueZero Ω x)) with hs|hs
  · exact near_energy hu gap B x hx hs he
  · simpa [slopeEnergy] using near_energy hu gap B (-x) (by simpa using hx)
      (by simpa using hs) (by simpa using he)

/-- A uniform second-order remainder for a simple ground level. -/
theorem ground_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      |perturbed B t - level Ω 1 - t * slopeEnergy B u| ≤ C * t^2 := by
  let l := level Ω 1
  let g := level Ω 2
  have hl : 0 < l := level_pos _ _
  have hg : 0 < g := level_pos _ _
  have hgl : 0 < g - l := sub_pos.mpr gap
  let C := (‖B‖ * (2 * Real.sqrt g))^2 * (1 + 2 * g / (g - l)) / 4
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), |t| * ‖B‖ * (g+l) < g-l :=
    (show Continuous (fun t : ℝ => |t| * ‖B‖ * (g+l)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hgl))
  filter_upwards [ht] with t h
  let S := {r | ∃ x : zeroGraph Ω, ‖valueZero Ω x‖ = 1 ∧ r = ‖gradZero Ω x‖^2 + t * slopeEnergy B x}
  have hm : l + t * slopeEnergy B u ∈ S := ⟨u,hu.unit,by rw [hu.energy]⟩
  have hb : l + t * slopeEnergy B u - C * t^2 ∈ lowerBounds S := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases he : ‖gradZero Ω x‖^2 < g
    · have hz : (slopeEnergy B u - slopeEnergy B x)^2 ≤
          4*C*(‖gradZero Ω x‖^2-l) := by
        refine (energy_control hu gap B x hx he).trans_eq ?_
        unfold C l g
        ring
      by_cases h0 : C = 0
      · rw [h0, mul_zero,zero_mul] at hz
        have e := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
        rw [h0,e,zero_mul,sub_zero]
        exact add_le_add (level_one_le x hx) le_rfl
      apply le_of_mul_le_mul_left _ (show 0 < C from hc.lt_of_ne (Ne.symm h0))
      linarith only [hz,sq_nonneg (slopeEnergy B u - slopeEnergy B x - 2*C*t)]
    · have hu' := bound_energy B u
      rw [hu.energy] at hu'
      have h1 : |t| * ‖B‖ ≤ 1 := by
        apply le_of_mul_le_mul_right _ (show 0 < g + l by positivity)
        linarith
      have h2 : t * (slopeEnergy B u - slopeEnergy B x) ≤
          |t| * (‖B‖ * l + ‖B‖ * ‖gradZero Ω x‖^2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add hu' (bound_energy B x))) (abs_nonneg _)
      linarith only [h,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (not_lt.mp he)),
        mul_nonneg hc (sq_nonneg t)]
  change |sInf S - l - t * slopeEnergy B u| ≤ _
  exact abs_le.mpr ⟨by linarith only [le_csInf (show S.Nonempty from ⟨_,hm⟩) hb],
    by linarith only [csInf_le ⟨_,hb⟩ hm,mul_nonneg hc (sq_nonneg t)]⟩

theorem ground_derivative : HasDerivAt (perturbed B) (slopeEnergy B u) 0 := by
  obtain ⟨C,hC,h⟩ := ground_expansion hu gap B
  have h0 : perturbed B 0 = level Ω 1 := by
    simpa [sub_eq_zero] using h.self_of_nhds
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have he' : ∀ᶠ t in 𝓝 (0:ℝ), C * |t| < ε :=
    (show Continuous (fun t : ℝ => C * |t|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using he))
  filter_upwards [h,he'] with t ht hc
  rw [zero_add,h0,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply ht.trans
  rw [← sq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc.le (abs_nonneg _)

end ShapeAnalysis.SpecGeo
