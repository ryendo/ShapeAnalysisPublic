import ShapeAnalysis.Variation.Splitting
import TriangleSimplicity.EquiGap
import Intval2Lean.Audit

/-! Exact ordered splitting of the equilateral doublet under opposite axial stretches. -/
noncomputable section
open Set SpectralGeometry SpectralGeometry.Sobolev
open ShapeAnalysis ShapeAnalysis.SpecGeo ShapeAnalysis.SpecGeo.Motion
open TriangleSimplicity TriangleSimplicity.Equi
namespace ShapeAnalysis.EquilateralSplitting
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- The inverse map is diag(1+t,1-t). -/
def stretch : Plane →L[ℝ] Plane := (reflect 1 0).adjoint

theorem stretch_apply (v : Plane) :
    stretch v 0 = v 0 ∧ stretch v 1 = -v 1 := by
  have h : stretch = reflect 1 0 := by
    ext1 w
    apply ext_inner_right ℝ
    intro y
    rw [stretch,ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply,
      Fin.sum_univ_two,Fin.sum_univ_two]
    simp [reflect]
  rw [h]
  simp [reflect]

private theorem dim : Module.finrank ℝ (sol Doublet.level) = 2 := by
  let L := sol Doublet.level
  let _ : FiniteDimensional ℝ L := P.solution_finite _
  let f := (valueZero Ω).toLinearMap.comp L.subtype
  have hi : Function.Injective f := (SpecGeo.Pullback.value_injective Ω).comp L.subtype_injective
  have he := LinearMap.finrank_range_of_inj hi
  unfold f at he
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  exact he.symm.trans levels.2.2.2.2

private theorem count : P.countLT Doublet.level = 1 := by
  have h₁ : P.countLT Doublet.level < 2 ∧ 2 ≤ P.countLE Doublet.level :=
    (P.level_eq_iff ⟨2,valid Ω 2⟩ _).mp levels.2.1
  have h₂ : P.countLT Doublet.level < 3 ∧ 3 ≤ P.countLE Doublet.level :=
    (P.level_eq_iff ⟨3,valid Ω 3⟩ _).mp levels.2.2.1
  have h := jump Doublet.level
  rw [levels.2.2.2.2] at h
  omega

private def axial (r : ℝ) := (reflect r 0).adjoint

variable {a : ℝ} (R : Trio a 0)
private def pairMap : ℝ × ℝ →ₗ[ℝ] zeroGraph Ω :=
  R.lift.comp ((0 : ℝ × ℝ →ₗ[ℝ] ℝ).prod (LinearMap.fst _ _ _) |>.prod (LinearMap.snd _ _ _))

private theorem pairMap_apply (x : ℝ × ℝ) :
    pairMap R x = x.1 • R.u + x.2 • R.v := by
  change R.lift ((0,x.1),x.2) = _
  simp [Trio.lift]

private theorem pair_range : LinearMap.range (pairMap R) = sol Doublet.level := by
  have hi : Function.Injective (pairMap R) := by
    intro x y h
    have he := congrArg R.coeff h
    change R.coeff (R.lift ((0,x.1),x.2)) = R.coeff (R.lift ((0,y.1),y.2)) at he
    rw [R.read,R.read] at he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1.2 he.2
  let _ : FiniteDimensional ℝ (sol Doublet.level) := P.solution_finite _
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    rw [pairMap_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ R.su) (Submodule.smul_mem _ _ R.sv)
  · refine le_of_eq (dim.trans ?_)
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_prod]; norm_num

private theorem rate_pair (x : ℝ × ℝ) :
    rate Ω (axial a) (pairMap R x) = 65.61 * (x.2^2-x.1^2) / (x.1^2+x.2^2) := by
  have hm : ‖valueZero Ω (pairMap R x)‖^2 = x.1^2+x.2^2 := by
    change Collapse.mass (R.lift ((0,x.1),x.2)) = _
    simp [R.mass_eq,Doublet.m0]
  have ha : SpecGeo.Pullback.action Ω (axial a) = (reflect a 0).compLpL 2 Ω.measure := by
    rw [SpecGeo.Pullback.action,axial,ContinuousLinearMap.adjoint_adjoint]
  rw [rate,hm,ha]
  change 2*bend a 0 (pairMap R x) / _ = _
  rw [pairMap_apply,R.low,Doublet.splitRate]
  ring

include R in
private theorem rate_range (v : zeroGraph Ω) (hv : v ∈ sol Doublet.level) :
    rate Ω (axial a) v ∈ Icc (-65.61) 65.61 := by
  rw [← pair_range R] at hv
  obtain ⟨x,rfl⟩ := hv
  rw [rate_pair]
  rcases (add_nonneg (sq_nonneg x.1) (sq_nonneg x.2)).eq_or_lt with e|e
  · rw [← e,div_zero]; norm_num
  · rw [mem_Icc,le_div_iff₀ e,div_le_iff₀ e]
    constructor <;> linarith only [sq_nonneg x.1,sq_nonneg x.2]

private theorem before_two : (compactProblem Ω).countLT (level Ω 2) = 1 := by
  rw [show level Ω 2 = _ from levels.2.1]
  exact count

private theorem before_three : (compactProblem Ω).countLT (level Ω 3) = 1 := by
  rw [show level Ω 3 = _ from levels.2.2.1]
  exact count

private theorem space_two : modes Ω 2 = sol Doublet.level := by
  unfold modes
  rw [show level Ω 2 = _ from levels.2.1]

private theorem space_three : modes Ω 3 = sol Doublet.level := by
  unfold modes
  rw [show level Ω 3 = _ from levels.2.2.1]

section
include R
private theorem lower_two : -65.61 ∈ lowerBounds (thresholds Ω (axial a) 2) := by
  rintro r ⟨S,hr⟩
  obtain ⟨v,hv,hn⟩ := S.vector
  exact (rate_range R v (space_two ▸ S.inside hv)).1.trans (hr v hv hn)

private theorem upper_two : -65.61 ∈ thresholds Ω (axial a) 2 := by
  have hu : R.u ≠ 0 := by
    intro e
    have hm := R.mu
    simp [Collapse.mass,e] at hm
  refine ⟨⟨Submodule.span ℝ {R.u},?_,?_⟩,?_⟩
  · rw [space_two]
    exact Submodule.span_le.mpr (singleton_subset_iff.mpr R.su)
  · rw [before_two,finrank_span_singleton hu]; norm_num
  · intro v hv hn
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hr : r ≠ 0 := fun e => hn (by rw [e,zero_smul])
    rw [show r • R.u = pairMap R (r,0) by simp [pairMap_apply],rate_pair]
    simp only [zero_pow (by decide : 2 ≠ 0),zero_sub,add_zero]
    rw [div_le_iff₀ (sq_pos_of_ne_zero hr)]
    exact le_of_eq (by ring)

private theorem lower_three : 65.61 ∈ lowerBounds (thresholds Ω (axial a) 3) := by
  rintro r ⟨S,hr⟩
  have hd := S.size
  rw [before_three] at hd
  have he : S.space = sol Doublet.level := by
    let _ : FiniteDimensional ℝ (sol Doublet.level) := P.solution_finite _
    apply Submodule.eq_of_le_of_finrank_le (S.inside.trans space_three.le)
    apply dim.le.trans
    change 3 ≤ 1 + Module.finrank ℝ S.space at hd
    omega
  have hv : R.v ≠ 0 := by
    intro e
    have hm := R.mv
    simp [Collapse.mass,e] at hm
  have h := hr R.v (he.symm ▸ R.sv) hv
  rw [show R.v = pairMap R (0,1) by simp [pairMap_apply],rate_pair] at h
  norm_num at h ⊢
  exact h

private theorem upper_three : 65.61 ∈ thresholds Ω (axial a) 3 := by
  refine ⟨⟨sol Doublet.level,space_three.ge,?_⟩,fun v hv _ => (rate_range R v hv).2⟩
  rw [before_three]
  exact Nat.add_le_add_left dim.ge 1

private theorem rates : splitRate Ω (axial a) 2 = -65.61 ∧ splitRate Ω (axial a) 3 = 65.61 :=
  ⟨IsLeast.csInf_eq ⟨upper_two R,lower_two R⟩,IsLeast.csInf_eq ⟨upper_three R,lower_three R⟩⟩

end

theorem right_rates : splitRate Ω stretch 2 = -65.61 ∧ splitRate Ω stretch 3 = 65.61 := by
  obtain ⟨S⟩ := trio moments (a := 1) (b := 0) (by norm_num)
  exact rates S

/-- Neither ordered level has a two-sided derivative at the doublet. -/
theorem crossing :
    ¬ DifferentiableAt ℝ (eigen Ω stretch 2) 0 ∧
    ¬ DifferentiableAt ℝ (eigen Ω stretch 3) 0 := by
  obtain ⟨S⟩ := trio moments (a := -1) (b := 0) (by norm_num)
  have hneg : -stretch = axial (-1) := by
    have he : reflect (-1) 0 = -reflect 1 0 := by
      ext v i
      fin_cases i <;> simp [reflect]
    rw [axial,he,stretch,map_neg]
  rw [differentiable_iff,differentiable_iff,hneg,right_rates.1,right_rates.2,(rates S).1,(rates S).2]
  norm_num

#intval2lean_check crossing

/-- Exact one-sided rates at the double eigenvalue, with no input data. -/
theorem doublet :
    level Ω 2 = level Ω 3 ∧
    HasDerivWithinAt (eigen Ω stretch 2) (-65.61) (Ioi 0) 0 ∧
    HasDerivWithinAt (eigen Ω stretch 3) 65.61 (Ioi 0) 0 := by
  obtain ⟨h₂,h₃⟩ := right_rates
  exact ⟨levels.2.1.trans levels.2.2.1.symm,h₂ ▸ splitting Ω stretch 2,
    h₃ ▸ splitting Ω stretch 3⟩

#intval2lean_check doublet

theorem stretch_norm : ‖stretch‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_plane,norm_plane,(stretch_apply x).1,(stretch_apply x).2,neg_sq]

private theorem window (i : SpectralIndex) (hi : level Ω i = Doublet.level) :
    BlockGap Ω i 55 200 (1/5) := by
  obtain ⟨_,hg,hl,hu,hv⟩ := Doublet.levels
  have hm : P.countLE Doublet.level = 3 := by
    rw [jump,count,levels.2.2.2.2]
  have h₁ : 1 ≤ P.countLE 55 :=
    (P.level_le_iff ⟨1,valid Ω 1⟩ 55).mp (levels.1.trans_le (by linarith))
  have h₂ : ¬ 2 ≤ P.countLE 55 :=
    fun h => (show 55 < Triangle.eigenvalue E 2 by rw [levels.2.1]; linarith).not_ge
      ((P.level_le_iff ⟨2,valid Ω 2⟩ 55).mpr h)
  have h₃ : 3 ≤ P.countLE 200 :=
    (P.level_le_iff ⟨3,valid Ω 3⟩ 200).mp (levels.2.2.1.trans_le (by linarith))
  have h₄ : ¬ 4 ≤ P.countLE 200 :=
    fun h => (show 200 < Triangle.eigenvalue E 4 by rw [levels.2.2.2.1]; linarith).not_ge
      ((P.level_le_iff ⟨4,valid Ω 4⟩ 200).mpr h)
  apply BlockGap.of_counts
  · linarith
  · linarith
  · rw [hi]
    exact (show P.countLE 55 = 1 by omega).trans count.symm
  · rw [hi]
    exact (show P.countLE 200 = 3 by omega).trans hm.symm
  · constructor <;> linarith

private theorem error (i : SpectralIndex) (hi : level Ω i = Doublet.level)
    {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/30) :
    |(eigen Ω stretch i t - Doublet.level)/t - splitRate Ω stretch i| ≤ 11193*t := by
  have hk : 6*t*‖stretch‖ ≤ 1/5 := by
    linarith only [hs,mul_le_mul_of_nonneg_left stretch_norm ht.le]
  rw [← hi]
  refine (splitting_error (window i hi) ht hk).trans (mul_le_mul_of_nonneg_right ?_ ht.le)
  rw [splitConstant,hi]
  have hu := Doublet.levels.2.2.2.1
  have hr := Doublet.levels.2.2.1
  have hn := pow_le_pow_left₀ (norm_nonneg _) stretch_norm 2
  linarith only [hu,mul_le_mul_of_nonneg_left hn (show 0 ≤ Doublet.level by linarith)]

/-- Certified finite-step estimates for the two ordered slopes. -/
theorem finite_error {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/30) :
    |(eigen Ω stretch 2 t - Doublet.level)/t - (-65.61)| ≤ 11193*t ∧
    |(eigen Ω stretch 3 t - Doublet.level)/t - 65.61| ≤ 11193*t := by
  obtain ⟨h₂,h₃⟩ := right_rates
  rw [← h₂,← h₃]
  exact ⟨error 2 levels.2.1 ht hs,error 3 levels.2.2.1 ht hs⟩

#intval2lean_check finite_error

end ShapeAnalysis.EquilateralSplitting
