import ShapeAnalysis.Applications.Pentagon.Domain

/-! Exact moments in the oblique coordinates X, Y. Horizontal sections have
length 3 below y = 1 and length 4-y above it. -/
open Set MeasureTheory SpectralGeometry ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
namespace ShapeAnalysis.Pentagon

private theorem slices {f : Plane → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂Ω.measure) =
      ∫ y in (0:ℝ)..3, ∫ x in y/4..(y/4 + min 3 (4-y)), f (point x y) := by
  let U := (Ω.carrier : Set Plane)
  let g := U.indicator f
  let e : ℝ × ℝ → Plane := fun z => point z.1 z.2
  have hm : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  have hu : MeasurableSet U := Ω.carrier.isOpen.measurableSet
  have hi : Integrable g volume := (integrable_indicator_iff hu).mpr (int_cont Ω hf)
  have hg : (∫ z, g z) = ∫ z, (g ∘ e) z := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  change (∫ x in U, f x) = _
  rw [← integral_indicator hu,hg,show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_symm _ ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : y ∈ Ioo (0:ℝ) 3
  · have he : y/4 ≤ y/4 + min 3 (4-y) := by
      rw [le_add_iff_nonneg_right,le_min_iff]
      constructor <;> linarith [hy.2]
    rw [indicator_of_mem hy,intervalIntegral.integral_of_le he,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    have h : point x y ∈ U ↔ x ∈ Ioo (y/4) (y/4 + min 3 (4-y)) := by
      change point x y ∈ region ↔ _
      simp only [region,mem_ofPred_eq,X,Y,point_zero,point_one,mem_Ioo,← sub_lt_iff_lt_add',
        lt_min_iff]
      constructor
      · rintro ⟨a,b,c,d,e⟩
        exact ⟨by linarith,by linarith,by linarith⟩
      rintro ⟨a,b,c⟩
      exact ⟨by linarith,hy.1,by linarith,by linarith,hy.2⟩
    simp only [Function.comp_apply,e,g,indicator,h]
  rw [indicator_of_notMem hy]
  have h (x : ℝ) : point x y ∉ U :=
    fun hx => hy ⟨(show point x y ∈ region from hx).2.1,hx.2.2.2.2⟩
  simp only [Function.comp_apply,e,g,indicator_of_notMem (h _),integral_zero]

private theorem power (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun x : ℝ => (x-c)^(n+1)/(n+1:ℝ)) ((t-c)^n) t := by
  have h := (((hasDerivAt_id' t).sub_const c).pow (n+1)).div_const (n+1:ℝ)
  simpa [mul_comm,mul_div_cancel_right₀,show (n:ℝ)+1 ≠ 0 by positivity] using h

private theorem primitive (n : ℕ) (a b : ℝ) :
    (∫ y in a..b, y^n) = (b^(n+1)-a^(n+1))/(n+1:ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (x-0)^(n+1)/(n+1:ℝ))
    (fun x _ => by simpa only [sub_zero] using power n 0 x)
    ((show Continuous (fun x : ℝ => x^n) by fun_prop).intervalIntegrable _ _)]
  simp [sub_div]

def beta : ℕ → ℕ → ℚ
  | 0,j => (3^(j+1)-1)/(j+1:ℚ)
  | i+1,j => (3^(j+1)-3^(i+1)+(i+1:ℚ)*beta i (j+1))/(j+1:ℚ)

private theorem beta_eq (i j : ℕ) :
    (∫ y in (1:ℝ)..3, (4-y)^i * y^j) = (beta i j : ℝ) := by
  induction i generalizing j with
  | zero => simp [primitive,beta]
  | succ i ih =>
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (4-y)^(i+1)) (-((i:ℝ)+1)*(4-x)^i) x := by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_neg_one,neg_mul,Pi.pow_def]
        using ((hasDerivAt_id' x).const_sub 4).pow (i+1)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (1:ℝ)) (b := 3) (u' := fun x => -((i:ℝ)+1)*(4-x)^i)
      (v' := fun x => x^j) (fun t _ => hd t)
      (v := fun x => x^(j+1)/(j+1:ℝ))
      (fun t _ => by simpa only [sub_zero] using power j 0 t)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have e (x : ℝ) : -((i:ℝ)+1)*(4-x)^i*(x^(j+1)/(j+1:ℝ)) =
      (-((i:ℝ)+1)/(j+1:ℝ))*((4-x)^i*x^(j+1)) := by ring
    simp_rw [e] at h
    rw [h,intervalIntegral.integral_const_mul,ih,beta]
    norm_num
    ring

def moment (i j : ℕ) : ℚ := (3^(i+1)/(j+1:ℚ) + beta (i+1) j)/(i+1:ℚ)

theorem moment_eq (i j : ℕ) :
    (∫ z, X z ^ i * Y z ^ j ∂Ω.measure) = (moment i j : ℝ) := by
  let g (y : ℝ) := min 3 (4-y) ^ (i+1) * y^j / (i+1:ℝ)
  have h (y : ℝ) :
      (∫ x in y/4..y/4+min 3 (4-y), X (point x y)^i * Y (point x y)^j) = g y := by
    simp only [X,Y,point_zero,point_one,intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => power i (y/4) t)
      ((show Continuous (fun x : ℝ => (x-y/4)^i) by fun_prop).intervalIntegrable _ _)]
    simp [g,div_mul_eq_mul_div]
  have hg : Continuous g := by unfold g; fun_prop
  rw [slices (f := fun z => X z ^ i * Y z ^ j) ((cx.pow i).mul (cy.pow j))]
  simp_rw [h]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 1)
    (hg.intervalIntegrable 1 3)]
  have h₁ : (∫ y in (0:ℝ)..1, g y) = ∫ y in (0:ℝ)..1, 3^(i+1)*y^j / (i+1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    simp [g,min_eq_left (show 3 ≤ 4-y by linarith [hy.2])]
  have h₂ : (∫ y in (1:ℝ)..3, g y) = ∫ y in (1:ℝ)..3, (4-y)^(i+1)*y^j / (i+1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] at hy
    simp [g,min_eq_right (show 4-y ≤ 3 by linarith [hy.1])]
  rw [h₁,h₂,intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,primitive,beta_eq,moment]
  push_cast
  simp
  ring

end ShapeAnalysis.Pentagon
