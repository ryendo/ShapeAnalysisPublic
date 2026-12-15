import ShapeAnalysis.Schrodinger.WaterEigenvalue
import ShapeAnalysis.Schrodinger.WaterAngleExclusion

/-! The variational value as an edge of the operator spectrum, including
at non-isolated points. A Hilbert form realization is required. There is
no rank-one test or hypothesis that the infimum is an eigenvalue. -/
noncomputable section
open InnerProductSpace Set
open scoped RealInnerProductSpace
namespace ShapeAnalysis.Schrodinger.Water.Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : Space} (P : Realization x E)

/-- Bounded Riesz representative of the weak Schrödinger equation with
spectral parameter t. -/
def pencil (t : ℝ) : E →L[ℝ] E := continuousLinearMapOfBilin (P.a - t • P.m)

theorem pencil_form (t : ℝ) (v w : E) :
    ⟪P.pencil t v,w⟫ = P.a v w - t * P.m v w :=
  continuousLinearMapOfBilin_apply (P.a - t • P.m) v w

private theorem symm_pencil (t : ℝ) (v w : E) :
    ⟪P.pencil t v,w⟫ = ⟪P.pencil t w,v⟫ := by
  rw [pencil_form,pencil_form,P.a_symm v w,P.m_symm v w]

/-- The bottom cannot have a bounded inverse. A positive inverse bound
would improve the Rayleigh lower bound uniformly on all unit trials. -/
theorem bottom_mem (hx : x ∈ shapes) : 0 ∈ spectrum ℝ (P.pencil (value x)) := by
  rw [spectrum.zero_mem_iff]
  intro hi
  obtain ⟨Q,hQ⟩ := hi.exists_right_inv
  let C := ‖Q‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have bound : value x + 1/C ≤ value x := by
    apply (value_spec hx).2.2.2
    rintro _ ⟨u,hu,rfl⟩
    let v := P.embed ⟨u,hu⟩
    have he : P.a v v = energy (system x) u := P.energy_eq _
    have hm : P.m v v = 1 := P.unit _
    have hv : 1 ≤ ‖v‖^2 := hm ▸ P.mle v
    have hi' : P.pencil (value x) (Q v) = v := by
      rw [← mul_apply_eq_comp,hQ,one_apply_eq_self]
    have hN : ⟪v,Q v⟫ ≤ C*‖v‖^2 := by
      apply (real_inner_le_norm _ _).trans
      apply (mul_le_mul_of_nonneg_left (Q.le_opNorm v) (norm_nonneg _)).trans
      unfold C
      nlinarith only [sq_nonneg ‖v‖]
    have hp : 0 ≤ ⟪P.pencil (value x) (C • v - Q v), C • v - Q v⟫ := by
      rw [pencil_form]
      exact sub_nonneg.mpr (P.lower_form hx _)
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right] at hp
    rw [symm_pencil _ _ v (Q v),hi',real_inner_self_eq_norm_sq,pencil_form,he,hm] at hp
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hc]
    apply le_of_mul_le_mul_left _ hc
    linarith only [hp,hN,mul_le_mul_of_nonneg_left hv hc.le]
  linarith only [bound,one_div_pos.mpr hc]

variable {s : ℝ}

omit [CompleteSpace E] in
theorem shift_pos (hx : x ∈ shapes) (hs : IsCoercive (P.a + s • P.m)) :
    0 < value x + s := by
  obtain ⟨k,hk,h⟩ := hs
  refine hk.trans_le (sub_le_iff_le_add.mp ?_)
  apply (value_spec hx).2.2.2
  rintro _ ⟨u,hu,rfl⟩
  let v := P.embed ⟨u,hu⟩
  have hm : P.m v v = 1 := P.unit _
  have hv : 1 ≤ ‖v‖^2 := hm ▸ P.mle v
  have hh : k*‖v‖*‖v‖ ≤ P.a v v + s*P.m v v := h v
  rw [hm,show P.a v v = energy (system x) u from P.energy_eq _] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hv hk.le]

omit [CompleteSpace E] in
theorem coercive_below (hx : x ∈ shapes) (hs : IsCoercive (P.a + s • P.m))
    {t : ℝ} (ht : t < value x) : IsCoercive (P.a - t • P.m) := by
  have hp := P.shift_pos hx hs
  obtain ⟨k,hk,h⟩ := hs
  let r := min 1 ((value x-t)/(value x+s))
  have hr : 0 < r := lt_min one_pos (div_pos (sub_pos.mpr ht) hp)
  refine ⟨r*k,mul_pos hr hk,fun v => ?_⟩
  have h1 : r ≤ 1 := min_le_left _ _
  have h2 : r*(value x+s) ≤ value x-t := (le_div_iff₀ hp).mp (min_le_right _ _)
  have he : k*‖v‖*‖v‖ ≤ P.a v v + s*P.m v v := h v
  have hm : 0 ≤ P.m v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (P.mpos v hv).le
  change _ ≤ P.a v v - t * P.m v v
  linarith only [mul_le_mul_of_nonneg_left he hr.le,
    mul_le_mul_of_nonneg_right h2 hm,
    mul_le_mul_of_nonneg_left (P.lower_form hx v) (sub_nonneg.mpr h1)]

theorem spectral_bottom (hx : x ∈ shapes) (hs : IsCoercive (P.a + s • P.m)) :
    IsLeast {t : ℝ | 0 ∈ spectrum ℝ (P.pencil t)} (value x) := by
  refine ⟨P.bottom_mem hx,?_⟩
  intro t ht
  by_contra! h
  have hc := P.coercive_below hx hs h
  have he : ⇑(P.pencil t) = ⇑hc.continuousLinearEquivOfBilin := by
    funext v
    apply ext_inner_right ℝ
    intro w
    rw [hc.continuousLinearEquivOfBilin_apply,pencil_form]
    rfl
  apply (spectrum.zero_mem_iff ℝ).mp ht
  rw [ContinuousLinearMap.isUnit_iff_bijective,he]
  exact hc.continuousLinearEquivOfBilin.bijective

/-- Spectral mapping by factorization of the two bounded operators. -/
theorem resolvent_mem (hs : IsCoercive (P.a + s • P.m)) {t : ℝ} (ht : t ≠ 0) :
    t ∈ spectrum ℝ (P.resolvent hs) ↔ 0 ∈ spectrum ℝ (P.pencil (t⁻¹-s)) := by
  let L := hs.continuousLinearEquivOfBilin
  let T := algebraMap ℝ (E →L[ℝ] E) t - P.resolvent hs
  have he : ⇑L ∘ ⇑T = (fun v : E => t • v) ∘ ⇑(P.pencil (t⁻¹-s)) := by
    funext v
    apply ext_inner_right ℝ
    intro w
    rw [Function.comp_apply,Function.comp_apply,show L = hs.continuousLinearEquivOfBilin from rfl,
      hs.continuousLinearEquivOfBilin_apply,real_inner_smul_left,pencil_form]
    simp only [T,sub_apply,ContinuousLinearMap.algebraMap_apply,add_apply,
      smul_apply,map_sub,map_smul,smul_eq_mul]
    have h := P.resolvent_eq hs v w
    field_simp
    linarith only [h,congrArg (fun z => t*z) h]
  have ht' : Function.Bijective (fun v : E => t • v) := (Equiv.smulRight ht).bijective
  rw [spectrum.mem_iff,spectrum.zero_mem_iff,ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective,← L.bijective.of_comp_iff' T,he,
    ht'.of_comp_iff']

theorem resolvent_top (hx : x ∈ shapes) (hs : IsCoercive (P.a + s • P.m)) :
    IsGreatest (spectrum ℝ (P.resolvent hs)) (value x+s)⁻¹ := by
  have hp := P.shift_pos hx hs
  constructor
  · rw [P.resolvent_mem hs (inv_ne_zero hp.ne'),inv_inv,add_sub_cancel_right]
    exact P.bottom_mem hx
  · intro t ht
    rcases le_or_gt t 0 with h|h
    · exact h.trans (inv_pos.mpr hp).le
    have he := (P.spectral_bottom hx hs).2 ((P.resolvent_mem hs h.ne').mp ht)
    simpa using (inv_le_inv₀ (inv_pos.mpr h) hp).mpr (show value x+s ≤ t⁻¹ by linarith)

omit [CompleteSpace E] in
theorem shift345 (hx : x ∈ shapes) (hs : IsCoercive (P.a + s • P.m)) :
    IsCoercive (P.a + (345:ℝ) • P.m) := by
  have ht : -345 < value x := by linarith only [screened_optimum.1,optimum_le hx]
  have he := P.coercive_below hx hs ht
  have eq : P.a + (345:ℝ) • P.m = P.a - (-345:ℝ) • P.m := by
    ext v w
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact he

end ShapeAnalysis.Schrodinger.Water.Realization
