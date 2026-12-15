import ShapeAnalysis.Schrodinger.WaterOptimization

/-! A trial construction independent of observed data. The result puts
the joint infimum strictly below zero uniformly in the angle and length
ratio. Dissociation into interacting fragments needs a lower threshold. -/

noncomputable section
open Set MeasureTheory Filter Function ShapeAnalysis.Schrodinger.Dilation
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

private def oxygen : Nuclei 1 where
  pos := fun _ => 0
  charge := fun _ => 8
  nonneg := by intros; norm_num
  positive := by simp

private def region10 : Set (Config 10) :=
  {x | (∀ i j, i ≠ j → 1 < ‖x i - x j‖) ∧ ∃ i, ‖x i‖ < 1/50}

private theorem near_exists :
    ∃ u : Wave 10, Trial spin u ∧ Core oxygen u ∧ tsupport u ⊆ region10 := by
  let e : Space := !₂[1,0,0]
  have hn : ‖e‖ = 1 := by
    have he : ‖e‖^2 = 1 := by simp [e,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    nlinarith [norm_nonneg e]
  let x : Config 10 := fun i => ((i.val:ℝ)*3+1/100) • e
  have hd (i j : Fin 10) (h : i ≠ j) : 1 < ‖x i - x j‖ := by
    unfold x
    rw [← sub_smul,norm_smul,hn,mul_one,Real.norm_eq_abs,lt_abs]
    rcases lt_or_gt_of_ne h with hi | hi
    · right
      have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hi)
      linarith
    · left
      have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt hi)
      linarith
  have hx : x ∈ safe oxygen := by
    constructor
    · intro i j he
      by_contra hh
      have hi := hd i j hh
      norm_num [he] at hi
    · intro i _
      change x i ≠ 0
      apply norm_pos_iff.mp
      rw [show x i = _ from rfl,norm_smul,hn,Real.norm_eq_abs]
      positivity
  have hs : region10 ∈ 𝓝 x := by
    have h1 : ∀ᶠ y : Config 10 in 𝓝 x, ∀ i j, i ≠ j → 1 < ‖y i - y j‖ := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      have hcont : Continuous (fun y : Config 10 => ‖y i - y j‖) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (hd i j hij))] with y hy
      exact fun _ => hy
    have h0 : ‖x 0‖ < 1/50 := by simp [x,norm_smul,hn]; norm_num
    have hcont : Continuous (fun y : Config 10 => ‖y 0‖) := by fun_prop
    filter_upwards [h1,hcont.continuousAt.eventually (gt_mem_nhds h0)] with y hy hz
    exact ⟨hy,0,hz⟩
  have perm (y : Config 10) (hy : y ∈ region10) (σ : Equiv.Perm (Fin 10)) :
      y ∘ σ ∈ region10 := by
    obtain ⟨ha,i,hi⟩ := hy
    exact ⟨fun _ _ h => ha _ _ (σ.injective.ne h),σ.symm i,by simpa using hi⟩
  obtain ⟨u,hu,he,hsub⟩ := core_near oxygen hx hs perm
  obtain ⟨v,hv,hc,hv'⟩ := hu.normalize he spin
  exact ⟨v,hv,hc,hv'.trans hsub⟩

private def near (i : Fin 10) (u : Wave 10) (y : Config 10) :=
  ‖y i‖⁻¹ * u y^2

variable {u : Wave 10}

private theorem near_int (h : Core oxygen u) (i : Fin 10) : Integrable (near i u) := by
  apply finite_density h.compact h.diff.continuous
  intro y hy
  have hn : y i ≠ 0 := (h.away hy).2 i 0
  exact (continuous_apply i).continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hn)

private theorem near_slice (h : Core oxygen u) (i : Fin 10) :
    (∫ y, near i u y) = ∫ y, ∫ x, attraction 0 (slice u i y) x := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm
  have hp := (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm
  let f := fun z : Space × Config 9 => near i u (e z)
  have hi : Integrable f (volume.prod volume) := hp.integrable_comp_of_integrable (near_int h i)
  rw [← hp.integral_comp' (near i u)]
  change (∫ z, f z ∂volume.prod volume) = _
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  simp [f,e,near,attraction,slice,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,div_eq_mul_inv,mul_comm]

private theorem near_lower (h : Trial spin u) (hc : Core oxygen u)
    (hs : tsupport u ⊆ region10) :
    50 ≤ ∑ i : Fin 10, ∫ y, ∫ x, attraction 0 (slice u i y) x := by
  simp_rw [← near_slice hc]
  have hi := integrable_finsetSum Finset.univ (fun i _ => near_int hc i)
  have he : (∫ y, 50 * u y ^ 2) ≤ ∫ y, ∑ i, near i u y := by
    apply integral_mono (h.mass.const_mul _) hi
    intro y
    have hn (j) : 0 ≤ near j u y :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
    by_cases hy : y ∈ tsupport u
    · obtain ⟨i,hi⟩ := (hs hy).2
      have hp := norm_pos_iff.mpr (show y i ≠ 0 from (hc.away hy).2 i 0)
      have hl : (50:ℝ) ≤ ‖y i‖⁻¹ := by
        rw [← one_div,le_div_iff₀ hp]
        linarith
      exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun j => near j u y) (fun j _ => hn j) (Finset.mem_univ i))
    · simp [near,image_eq_zero_of_notMem_tsupport hy]
  rwa [integral_const_mul,h.unit,mul_one,integral_finsetSum _ (fun i _ => near_int hc i)] at he

private theorem pairs_upper (h : Trial spin u) (hs : tsupport u ⊆ region10) :
    (∫ x, pairDensity u x) ≤ 100 := by
  have he : (∫ x, pairDensity u x) ≤ ∫ x, 100 * u x^2 := by
    apply integral_mono h.pairs (h.mass.const_mul _)
    intro x
    by_cases hx : x ∈ tsupport u
    · have hh (i : Fin 10) : (∑ j ∈ Finset.Ioi i, ‖x i-x j‖⁻¹) ≤ 10 := by
        calc
          _ ≤ ∑ _j ∈ Finset.Ioi i, (1:ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have ht := ((hs hx).1 i j (Finset.mem_Ioi.mp hj).ne).le
            simpa using inv_anti₀ zero_lt_one ht
          _ ≤ ∑ _j : Fin 10, (1:ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; norm_num)
          _ = 10 := by norm_num
      unfold pairDensity
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      convert Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i) using 1
      norm_num
    · simp [pairDensity,image_eq_zero_of_notMem_tsupport hx]
  rwa [integral_const_mul,h.unit,mul_one] at he

private theorem W_upper (h : Trial spin u) (hc : Core oxygen u)
    (hs : tsupport u ⊆ region10) (x : Space) :
    W x u ≤ (system x).repulsion - 300 := by
  have hi (i : Fin 10) :
      (∫ y, oneBody (system x) (slice u i y)) ≤
      (∫ y, half (slice u i y)) - 8 * (∫ y, ∫ z, attraction 0 (slice u i y) z) := by
    have hk : Integrable (fun y => half (slice u i y)) := (h.kfinite i).div_const 2
    rw [← integral_const_mul,← integral_sub hk ((h.pfinite i 0).const_mul _)]
    apply integral_mono (h.finite (system x) i) (hk.sub ((h.pfinite i 0).const_mul _))
    intro y
    apply sub_le_sub (le_refl _)
    let f := fun j => (system x).charge j * ∫ z, attraction ((system x).pos j) (slice u i y) z
    have hf j : 0 ≤ f j := mul_nonneg ((system x).nonneg j)
      (integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
    exact Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ 0)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at he
  unfold W energy T
  linarith only [he,near_lower h hc hs,pairs_upper h hs]

/-- The same normalized trial works uniformly on the low-repulsion region.
The claim concerns the sum of Coulomb terms before optimizing scale. -/
theorem attractive_trial :
    ∃ u, Trial spin u ∧ ∀ x : Space, (system x).repulsion ≤ 1 → W x u ≤ -299 := by
  obtain ⟨v,hv,hc,hs⟩ := near_exists
  exact ⟨v,hv,fun x hx => by linarith only [W_upper hv hc hs x,hx]⟩

/-- A common strict negative upper bound along every nuclear ray.
The optimizing radius may depend on the ratio and angle. -/
theorem negative_rays :
    ∃ ε > 0, ∀ x ∈ shapes, ∃ r > 0, value (scale r x) ≤ -ε := by
  obtain ⟨v,hv,ha⟩ := attractive_trial
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c = (T v)⁻¹ := ⟨_,rfl⟩
  have ht := T_pos hv
  have hp : 0 < c := hc.symm ▸ inv_pos.mpr ht
  refine ⟨c,hp,?_⟩
  intro x hx
  let a := max 1 (system x).repulsion
  have h1 : 1 ≤ a := le_max_left _ _
  have h2 : (system x).repulsion ≤ a := le_max_right _ _
  have h3 : 0 < a := zero_lt_one.trans_le h1
  have h4 : (system (scale a x)).repulsion ≤ 1 := by
    have he : (system x).repulsion = a * (system (scale a x)).repulsion := by
      refine Dilation.repulsion (S := system x) (R := system (scale a x)) h3 ?_ rfl
      intro j
      ext i
      fin_cases i <;> fin_cases j <;> simp [system,scale,mul_assoc]
    exact le_of_mul_le_mul_left (by rw [← he,mul_one]; exact h2) h3
  have hw := ha _ h4
  refine ⟨c⁻¹*a,mul_pos (inv_pos.mpr hp) h3,?_⟩
  rw [← scale_scale]
  have hr := inv_pos.mpr hp
  have h := BO.upper _ (value_spec (scale_valid hr (scale_valid h3 hx))) (trial (inv_pos.mpr hr) hv)
  rw [dilated hr _ hv,inv_inv] at h
  have he : c^2*T v = c := by rw [hc]; field_simp
  linarith only [h,he,hp,mul_le_mul_of_nonneg_left hw hp.le]

theorem strength_pos {x : Space} (hx : x ∈ shapes) : 0 < strength x := by
  obtain ⟨_,he,h⟩ := negative_rays
  obtain ⟨_,hr,hi⟩ := h x hx
  linarith only [he,hi,ray_bound hx hr]

theorem optimum_neg : optimum < 0 := by
  obtain ⟨x,hx,_⟩ := bounded_minimum (B := 1) one_pos
  linarith only [strength_pos hx.1,strength_bound hx.1]

end ShapeAnalysis.Schrodinger.Water
