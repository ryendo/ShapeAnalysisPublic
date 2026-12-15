import ShapeAnalysis.Numerics.FEM.ReferenceArea

/-! Integration of arbitrary monomials in the translated leg coordinates. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
namespace ShapeAnalysis.FEM.Reference

private theorem power_deriv (i : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1+t)^(i+1)/(i+1:ℝ)) ((1+x)^i) x := by
  have h := (((hasDerivAt_id' x).const_add 1).pow (i+1)).div_const (i+1:ℝ)
  simpa [mul_comm, mul_div_cancel_right₀, show (i:ℝ)+1 ≠ 0 by positivity] using h

private theorem power_integral (i : ℕ) (b : ℝ) :
    (∫ y in (-1:ℝ)..b, (1+y)^i) = (1+b)^(i+1)/(i+1:ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => power_deriv i x)
    ((show Continuous (fun y : ℝ => (1+y)^i) by fun_prop).intervalIntegrable _ _)]
  simp

private theorem beta (i j : ℕ) :
    (∫ t in (-1:ℝ)..2, (1+t)^i * (2-t)^j) =
      3^(i+j+1) * i.factorial * j.factorial / ((i+j+1).factorial:ℝ) := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, power_integral, Nat.add_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show (1:ℝ)+2=3 by norm_num]
    field_simp
  | succ j ih =>
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (2-y)^(j+1)) (-((j:ℝ)+1)*(2-x)^j) x := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_neg_one, neg_mul, Pi.pow_def] using ((hasDerivAt_id' x).const_sub 2).pow (j+1)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (-1:ℝ)) (b := 2) (u' := fun x => -((j:ℝ)+1)*(2-x)^j)
      (v' := fun x => (1+x)^i) (fun x _ => hd x) (fun x _ => power_deriv i x)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [sub_self, add_neg_cancel, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_div, mul_zero,
      zero_sub] at h
    simp_rw [show ∀ x : ℝ, (1+x)^i*(2-x)^(j+1) = (2-x)^(j+1)*(1+x)^i from fun x => mul_comm _ _]
    rw [h]
    have e (x : ℝ) : -((j:ℝ)+1)*(2-x)^j * ((1+x)^(i+1)/(i+1:ℝ)) =
        (-((j:ℝ)+1)/(i+1:ℝ)) * ((1+x)^(i+1)*(2-x)^j) := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, ih, show i+1+j = i+(j+1) by omega,
      Nat.factorial_succ i, Nat.factorial_succ j]
    push_cast
    field_simp


theorem slices {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂domain.measure) =
      ∫ x in (-1:ℝ)..2, ∫ y in (-1:ℝ)..(1-x), f (point x y) := by
  let U := (domain.carrier : Set Plane)
  let g := U.indicator f
  let e : ℝ × ℝ → Plane := fun z => point z.1 z.2
  have hm : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  have hu : MeasurableSet U := domain.carrier.isOpen.measurableSet
  have hi : Integrable g volume := (integrable_indicator_iff hu).mpr (int_cont domain hf)
  have hg : (∫ z, g z) = ∫ z, (g ∘ e) z := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  change (∫ x in U, f x) = _
  rw [← integral_indicator hu, hg, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 2),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ Ioo (-1:ℝ) 2
  · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (by linarith [hx.2] : (-1:ℝ) ≤ 1-x),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    have h : point x y ∈ U ↔ y ∈ Ioo (-1:ℝ) (1-x) := by
      rw [show point x y ∈ U ↔ _ from coords _]
      simp only [point_zero, point_one, hx.1, true_and, mem_Ioo, lt_sub_iff_add_lt, add_comm y]
    simp only [Function.comp_apply, e, g, indicator, h]
  rw [indicator_of_notMem hx]
  have h (y : ℝ) : point x y ∉ U := by
    intro h
    obtain ⟨h₁,h₂,h₃⟩ := (coords _).mp h
    simp only [point_zero, point_one] at *
    exact hx ⟨h₁,by linarith⟩
  simp only [Function.comp_apply, e, g, indicator_of_notMem (h _), integral_zero]

/-- Integral of translated coordinate powers, valid also at zero exponents. -/
theorem moment (i j : ℕ) :
    (∫ x, side 0 x ^ i * side 1 x ^ j ∂domain.measure) =
      3^(i+j+2) * i.factorial * j.factorial / ((i+j+2).factorial:ℝ) := by
  have hc (k) : Continuous (side k) :=
    continuous_const.add (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).continuous
  rw [slices (f := fun x => side 0 x ^ i * side 1 x ^ j) (((hc 0).pow i).mul ((hc 1).pow j))]
  simp only [side, point_zero, point_one, intervalIntegral.integral_const_mul, power_integral,
    show ∀ x : ℝ, 1+(1-x) = 2-x by intro x; ring, ← mul_div_assoc]
  rw [intervalIntegral.integral_div, beta, Nat.factorial_succ j,
    show i+(j+1)+1 = i+j+2 by omega]
  push_cast
  field_simp

end ShapeAnalysis.FEM.Reference
