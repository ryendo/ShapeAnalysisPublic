import ShapeAnalysis.Schrodinger.WaterPacking
import ShapeAnalysis.Schrodinger.WaterScreening

/-! Explicit upper bounds on the interacting variational surface.
The comparison deliberately allows nine electrons to escape. -/
noncomputable section
open Set MeasureTheory Filter ShapeAnalysis.Schrodinger.CompactOrbital
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water
namespace Packets

private def weight (v : Space → ℝ) (z : Space) := if ‖z‖ ≤ 1/2 then v z^2 else 0

private def count (u : Wave 10) (i : Fin 10) (x : Config 10) :=
  if ‖x i‖ ≤ 1/2 then u x^2 else 0

variable {u : Wave 10} {R c : ℝ} (hR : 1 ≤ R)
private theorem count_int (h : Trial spin u) (i : Fin 10) : Integrable (count u i) := by
  have hm : MeasurableSet {x : Config 10 | ‖x i‖ ≤ 1/2} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h.mass.indicator hm

private theorem split_count (h : Trial spin u) (i : Fin 10) :
    Integrable (fun y => ∫ z, weight (slice u i y) z) ∧
    (∫ x, count u i x) = ∫ y, ∫ z, weight (slice u i y) z := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm
  have hp := (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm
  let f := fun p : Space × Config 9 => count u i (e p)
  have hi : Integrable f (volume.prod volume) := hp.integrable_comp_of_integrable (count_int h i)
  have he : (fun y => ∫ z, weight (slice u i y) z) = fun y => ∫ z, f (z,y) := by
    funext y
    simp [weight,f,count,e,slice,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  rw [he,← hp.integral_comp' (count u i)]
  exact ⟨hi.integral_prod_right,integral_prod_symm f hi⟩

private theorem occupied (h : Trial spin u) (hu : ∀ x, u x = c * (pack hR).wave x) :
    1 ≤ ∑ i, ∫ x, count u i x := by
  rw [← integral_finsetSum _ (fun i _ => count_int h i),← h.unit]
  apply integral_mono h.mass (integrable_finsetSum _ fun i _ => count_int h i)
  intro x
  by_cases hz : u x = 0
  · simp [count,hz]
  obtain ⟨i,hi⟩ := (covered hR hu hz).1
  have hn (j : Fin 10) : 0 ≤ count u j x := by unfold count; split <;> positivity
  exact (show u x^2 = count u i x by rw [count,if_pos hi]).trans_le
    (Finset.single_le_sum (f := fun j => count u j x) (fun j _ => hn j) (Finset.mem_univ i))

private theorem one_upper (x : Space) {v : Space → ℝ} (hv : Slice v)
    {j : Fin 10} {d : ℝ}
    (he : ∀ z, v z = d * bump ((pack hR).rad j) ((pack hR).center j) z) :
    oneBody (system x) v ≤
      11/(2*R^2) * (∫ z, v z^2) - 341/16 * (∫ z, weight v z) := by
  have hm : 0 ≤ ∫ z, v z^2 := integral_nonneg fun _ => sq_nonneg _
  have hle : oneBody (system x) v ≤ (∫ z, kin v z)/2 - 8 * (∫ z, attraction 0 v z) := by
    apply sub_le_sub (le_refl _)
    let f := fun k => (system x).charge k * (∫ z, attraction ((system x).pos k) v z)
    have hf k : 0 ≤ f k := mul_nonneg ((system x).nonneg k)
      (integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
    exact Finset.single_le_sum (f := f) (fun k _ => hf k) (Finset.mem_univ 0)
  obtain ⟨hk,ha⟩ := ratios ((pack hR).pos j) hv he
  have hball (z) (hz : v z ≠ 0) : ‖z - (pack hR).center j‖ ≤ (pack hR).rad j := by
    rw [he] at hz
    exact (inside ((pack hR).pos j) (right_ne_zero_of_mul hz)).le
  by_cases hj : j = 0
  · subst j
    have hw : weight v = fun z => v z^2 := by
      funext z
      by_cases hz : v z = 0
      · simp [weight,hz]
      have hh := hball z hz
      simp only [first_center,first_rad,sub_zero] at hh
      rw [weight,if_pos hh]
    rw [first_rad] at hk
    rw [first_center,first_rad] at ha
    rw [hw]
    have hh : 0 ≤ 11/(2*R^2)*(∫ z, v z^2) := by positivity
    linarith only [hle,hk,ha,hh]
  · have hw : weight v = fun _ => 0 := by
      funext z
      unfold weight
      split
      next hz =>
        have he : v z = 0 := by
          by_contra hh
          apply hj
          apply (pack hR).unique (hball z hh)
          simpa [first_rad,first_center] using hz
        simp [he]
      next => rfl
    rw [rest_rad hR hj] at hk
    rw [hw,integral_zero]
    have hp : 0 ≤ ∫ z, attraction 0 v z :=
      integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
    rw [show 11/(2*R^2) = 11/R^2/2 by ring]
    linarith only [hle,hk,hp]

theorem trial_bound (x : Space) (h : Trial spin u) (hu : ∀ y, u y = c * (pack hR).wave y) :
    energy (system x) u ≤ (system x).repulsion - 341/16 + 55/R^2 + 100/R := by
  have hi (i : Fin 10) :
      (∫ y, oneBody (system x) (slice u i y)) ≤
        11/(2*R^2) - 341/16 * ∫ y, count u i y := by
    obtain ⟨hci,hce⟩ := split_count h i
    obtain ⟨hmi,hme⟩ := slice_mass h i
    have he := integral_mono_ae (h.finite (system x) i)
      ((hmi.const_mul (11/(2*R^2))).sub (hci.const_mul (341/16))) (by
        filter_upwards [h.regular i] with y hy
        obtain ⟨j,d,hj⟩ := (pack hR).single_slice c i y
        rw [← show u = _ from funext hu] at hj
        exact one_upper hR x hy hj)
    simp only [Pi.sub_apply] at he
    rw [integral_sub (hmi.const_mul _) (hci.const_mul _),integral_const_mul,
      integral_const_mul,hme,mul_one,← hce] at he
    exact he
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  norm_num at hs
  unfold energy
  have hd : 10*(11/(2*R^2)) = 55/R^2 := by ring
  linarith only [hs,hd,occupied hR h hu,pairs_upper hR h hu]

end Packets

theorem explicit_trial {R : ℝ} (hR : 1 ≤ R) :
    ∃ u, Trial spin u ∧ ∀ x : Space, energy (system x) u ≤
      (system x).repulsion - 341/16 + 55/R^2 + 100/R := by
  obtain ⟨c,hc⟩ := Packets.admissible hR
  exact ⟨_,hc,fun x => Packets.trial_bound hR x hc (fun _ => rfl)⟩

theorem oxygen_upper {x : Space} (hx : x ∈ shapes) :
    value x ≤ (system x).repulsion - 341/16 := by
  have ht : Tendsto (fun R : ℝ => (system x).repulsion - 341/16 + 55/R^2 + 100/R)
      atTop (𝓝 ((system x).repulsion - 341/16)) := by
    have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa [div_eq_mul_inv,inv_pow] using
      ((tendsto_const_nhds (x := (system x).repulsion - 341/16)).add
        ((hi.pow 2).const_mul 55)).add (hi.const_mul 100)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with R hR
  obtain ⟨v,hv,he⟩ := explicit_trial hR
  exact (BO.upper _ (value_spec hx) hv).trans (he _)

/-- The trial bound survives arbitrary choices of angle and bond ratio. -/
theorem ray_trial_lower {x : Space} (hx : x ∈ shapes) : 341/16 ≤ strength x := by
  have ht : Tendsto (fun a : ℝ => (system x).repulsion/a - 341/16) atTop (𝓝 (-(341/16))) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (system x).repulsion).sub_const (341/16)
  suffices -strength x ≤ -(341/16) from neg_le_neg_iff.mp this
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with a ha
  have he : (system (scale a x)).repulsion = (system x).repulsion/a := by
    rw [eq_div_iff ha.ne',mul_comm]
    symm
    refine Dilation.repulsion (S := system x) (R := system (scale a x)) ha ?_ rfl
    intro j
    ext i
    fin_cases i <;> fin_cases j <;> simp [system,scale,mul_assoc]
  rw [← he]
  exact (ray_bound hx ha).trans (oxygen_upper (scale_valid ha hx))

theorem energy_interval : optimum ∈ Icc (-(44065/128)) (-(341/16)) := by
  obtain ⟨x,hx,_⟩ := bounded_minimum (B := 1) one_pos
  exact ⟨screened_optimum.1,by linarith only [ray_trial_lower hx.1,strength_bound hx.1]⟩

end ShapeAnalysis.Schrodinger.Water
