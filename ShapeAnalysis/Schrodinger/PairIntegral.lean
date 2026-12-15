import ShapeAnalysis.Schrodinger.PairScreening

/-! Passing the pointwise screening inequality through the full
configuration integral and the single-electron slices of a trial. -/
noncomputable section
open MeasureTheory Set Filter
namespace ShapeAnalysis.Schrodinger.Screening
variable {n : ℕ}

/-- Coincidences with the centre and the electron diagonals have zero volume. -/
theorem ae_distinct (c : Space) :
    ∀ᵐ x : Config (n+1), Function.Injective x ∧ ∀ i, x i ≠ c := by
  have avoid (g : Config n → Space) (hg : Measurable g) :
      ∀ᵐ p : Space × Config n ∂volume.prod volume, p.1 ≠ g p.2 := by
    have hm : MeasurableSet {p : Space × Config n | p.1 ≠ g p.2} :=
      (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)).compl
    rw [Measure.ae_prod_iff_ae_ae hm,Measure.ae_ae_comm (p := fun x y => x ≠ g y) hm]
    filter_upwards with y
    simp [ae_iff]
  have diff : ∀ᵐ x : Config (n+1), ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    have hp := (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm
    rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable
      (by simp only [h,ne_eq,not_false_eq_true,true_implies]; exact
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl)]
    simp only [← hk,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact (avoid (fun y => y k) (measurable_pi_apply k)).mono fun p hp _ => hp
  have centre : ∀ᵐ x : Config (n+1), ∀ i, x i ≠ c := by
    refine ae_all_iff.mpr fun i => ?_
    have hp := (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm
    rw [← hp.map_eq,ae_map_iff (p := fun x : Config (n+1) => x i ≠ c) hp.measurable.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_apply_same]
    exact avoid (fun _ => c) measurable_const
  filter_upwards [diff,centre] with x hx hc
  exact ⟨fun i j h => by_contra fun hij => hx i j hij h,hc⟩

def correction (a b : ℝ) (c x : Space) :=
  a * (‖x-c‖ + b)⁻¹ - 1/4 * ‖x-c‖⁻¹

def density (a b : ℝ) (c : Space) (v : Space → ℝ) (x : Space) :=
  correction a b c x * v x^2

variable {a b : ℝ} {c : Space} {v : Space → ℝ}

private theorem soft {α : Type} [MeasurableSpace α] {μ : Measure α}
    (hb : 0 < b) {x : α → Space} (hx : Measurable x) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun z => (‖x z-c‖ + b)⁻¹ * f z) μ := by
  apply hf.bdd_mul (c := b⁻¹) (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),← one_div,← one_div]
  exact one_div_le_one_div_of_le hb (le_add_of_nonneg_left (norm_nonneg _))

theorem density_int (hv : Slice v) (hb : 0 < b) (a : ℝ) (c : Space) :
    Integrable (density a b c v) := by
  have ht := ((soft (c := c) hb measurable_id hv.mass).const_mul a).sub
    ((hv.potential c).const_mul (1/4))
  refine ht.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply,id_eq,density,correction,attraction,div_eq_mul_inv]
  ring

variable {s : Fin (n+1) → Bool} {u : Wave (n+1)}

private def full (a b : ℝ) (c : Space) (i : Fin (n+1)) (u : Wave (n+1)) (x : Config (n+1)) :=
  correction a b c (x i) * u x^2

private theorem hard_int (h : Trial s u) (i : Fin (n+1)) (c : Space) :
    Integrable (fun x => u x^2 / ‖x i-c‖) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm
  have hp := (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm
  have hm : AEStronglyMeasurable (fun x => u x^2 / ‖x i-c‖) volume :=
    by simp_rw [div_eq_mul_inv]; exact h.mass.aestronglyMeasurable.mul (show Measurable (fun x : Config (n+1) => ‖x i-c‖⁻¹) by fun_prop).aestronglyMeasurable
  apply (hp.integrable_comp hm).mp
  apply (integrable_prod_iff' (hm.comp_quasiMeasurePreserving hp.quasiMeasurePreserving)).mpr
  have eq (x : Space) (y : Config n) :
      u (e (x,y))^2 / ‖e (x,y) i-c‖ = attraction c (slice u i y) x := by
    simp [e,attraction,slice,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  change (∀ᵐ y, Integrable (fun x => u (e (x,y))^2 / ‖e (x,y) i-c‖)) ∧
    Integrable (fun y => ∫ x, ‖u (e (x,y))^2 / ‖e (x,y) i-c‖‖)
  simp_rw [eq,Real.norm_eq_abs,show ∀ y x, |attraction c (slice u i y) x| =
    attraction c (slice u i y) x from fun y x => abs_of_nonneg (by unfold attraction; positivity)]
  exact ⟨(h.regular i).mono fun _ hy => hy.potential c,h.pfinite i c⟩

private theorem full_int (h : Trial s u) (hb : 0 < b) (a : ℝ) (c : Space) (i : Fin (n+1)) :
    Integrable (full a b c i u) := by
  have ht := ((soft (c := c) hb (measurable_pi_apply i) h.mass).const_mul a).sub
    ((hard_int h i c).const_mul (1/4))
  refine ht.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply,full,correction,div_eq_mul_inv]
  ring

def sliced (a b : ℝ) (c : Space) (u : Wave (n+1)) (i : Fin (n+1)) (y : Config n) :=
  ∫ x, density a b c (slice u i y) x

private theorem disintegrate (h : Trial s u) (hb : 0 < b) (a : ℝ) (c : Space)
    (i : Fin (n+1)) : Integrable (sliced a b c u i) ∧
    (∫ x, full a b c i u x) = ∫ y, sliced a b c u i y := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm
  have hp := (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm
  let f := fun z : Space × Config n => full a b c i u (e z)
  have hi : Integrable f (volume.prod volume) :=
    hp.integrable_comp_of_integrable (full_int h hb a c i)
  have he : sliced a b c u i = fun y => ∫ x, f (x,y) := by
    funext y
    simp [sliced,density,f,full,e,slice,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  rw [he,← hp.integral_comp' (full a b c i u)]
  exact ⟨hi.integral_prod_right,integral_prod_symm f hi⟩

theorem sliced_int (h : Trial s u) (hb : 0 < b) (a : ℝ) (c : Space) (i : Fin (n+1)) :
    Integrable (sliced a b c u i) := (disintegrate h hb a c i).1

theorem pair_integral (h : Trial s u) (hb : 0 < b) (a : ℝ) (c : Space) :
    (∑ i, ∫ y, sliced a b c u i y) ≤ (∫ x, pairDensity u x) + a^2/(4*b) := by
  have hi := integrable_finsetSum Finset.univ fun i _ => full_int h hb a c i
  have he : (∫ x, ∑ i, full a b c i u x) ≤
      ∫ x, pairDensity u x + a^2/(4*b) * u x^2 := by
    apply integral_mono_ae hi (h.pairs.add (h.mass.const_mul _))
    filter_upwards [ae_distinct c] with x hx
    simp only [Pi.add_apply,full,correction,← Finset.sum_mul,pairDensity,← add_mul]
    exact mul_le_mul_of_nonneg_right (pair_lower x c hx.1 hx.2 hb a) (sq_nonneg _)
  rw [integral_finsetSum _ (fun i _ => full_int h hb a c i),
    integral_add h.pairs (h.mass.const_mul _),integral_const_mul,h.unit,mul_one] at he
  simp_rw [fun i => (disintegrate h hb a c i).2] at he
  exact he

end ShapeAnalysis.Schrodinger.Screening
