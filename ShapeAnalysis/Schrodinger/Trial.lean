import ShapeAnalysis.Schrodinger.Antisymmetric

/-! Nonemptiness and finiteness of the interacting variational surface. -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ShapeAnalysis.Schrodinger
variable {n m : ℕ} {R : Nuclei m}

theorem regular_of_compact {u : Space → ℝ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (a : Space) : RegularAt a u := by
  have hf (w : Direction) : HasCompactSupport (flux (ray a u w)) := by
    have hw : (w : Space) ≠ 0 := norm_ne_zero_iff.mp (by simp)
    have hs : HasCompactSupport (ray a u w) := hc.comp_isClosedEmbedding
      ((Homeomorph.addRight a).isClosedEmbedding.comp (isClosedEmbedding_smul_left hw))
    exact HasCompactSupport.intro hs (fun r hr => by
      simp [flux,image_eq_zero_of_notMem_tsupport hr])
  refine ⟨fun x _ => hd.differentiable one_ne_zero x,hd.continuous.continuousAt,?_,?_⟩
  · intro w
    exact (hf w).is_zero_at_infty.mono_left atTop_le_cocompact
  · intro w
    have hu : ContDiff ℝ 1 (ray a u w) :=
      hd.comp (f := fun t : ℝ => t • (w : Space) + a) (by fun_prop)
    have ht : ContDiff ℝ 1 (flux (ray a u w)) := by unfold flux; fun_prop
    exact ((ht.continuous_deriv le_rfl).integrable_of_hasCompactSupport (hf w).deriv).integrableOn

theorem finite_density {F : Type} [NormedAddCommGroup F] [MeasureSpace F]
    [BorelSpace F] [IsFiniteMeasureOnCompacts (volume : Measure F)]
    {f v : F → ℝ} (hc : HasCompactSupport f) (hd : Continuous f)
    (hv : ∀ x ∈ tsupport f, ContinuousAt v x) :
    Integrable (fun x => v x * f x ^ 2) := by
  have hi : Continuous (fun x => v x * f x ^ 2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport f
    · exact (hv x hx).mul (hd.continuousAt.pow _)
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change f y = 0 at hy
    simp [hy]
  exact hi.integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx])

variable {u : Wave (n+1)}

private theorem Core.pairs (h : Core R u) : Integrable (pairDensity u) := by
  apply finite_density h.compact h.diff.continuous
  intro x hx
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  exact ((continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt).norm.inv₀
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((h.away hx).1.ne (Finset.mem_Ioi.mp hj).ne)))

private def insert (i : Fin (n+1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm

private theorem ins_diff (i : Fin (n+1)) : ContDiff ℝ 1 (insert i) := by
  apply contDiff_pi.mpr
  rw [Fin.forall_iff_succAbove i]
  simp only [insert, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_fst,fun j => (contDiff_apply ℝ Space j).comp contDiff_snd⟩

private theorem Core.ins_compact (h : Core R u) (i : Fin (n+1)) :
    HasCompactSupport (u ∘ insert i) := by
  have hcont : Continuous (insert i).symm := by
    simp only [insert, MeasurableEquiv.symm_symm, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_symm_mk]
    exact (continuous_apply i).prodMk (continuous_pi fun j => continuous_apply (i.succAbove j))
  apply HasCompactSupport.of_support_subset_isCompact (h.compact.image hcont)
  intro p hp
  exact ⟨insert i p, subset_tsupport u hp, (insert i).symm_apply_apply _⟩

private theorem integrable_pole {v : Space → ℝ} (hd : Continuous v)
    (hc : HasCompactSupport v) (a : Space) (k : ℕ) (hk : k < 3) :
    Integrable (fun x => v x ^ 2 / ‖x-a‖^k) := by
  have hp : LocallyIntegrable (fun x : Space => (‖x‖^k)⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := (k:ℝ)) (by simp [Space])
      (by simpa [Space] using hk) ?_ ?_
    · simp
    · exact ((measurable_id.norm.pow_const k).inv).aestronglyMeasurable
  have hs : HasCompactSupport (fun x => v (x+a) ^ 2) := by
    apply HasCompactSupport.intro (hc.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding)
    intro x hx
    have he := image_eq_zero_of_notMem_tsupport hx
    change v (x+a) = 0 at he
    simp [he]
  have hi := hp.integrable_smul_left_of_hasCompactSupport
    ((hd.comp (continuous_id.add continuous_const)).pow 2) hs
  simpa [Function.comp_def,smul_eq_mul,div_eq_mul_inv] using hi.comp_sub_right a

theorem hardy_of_compact {v : Space → ℝ} (hd : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) (a : Space) : HardyAt a v := by
  have hf (w : Direction) : HasCompactSupport (hflux (ray a v w)) := by
    have hw : (w : Space) ≠ 0 := norm_ne_zero_iff.mp (by simp)
    have hs : HasCompactSupport (ray a v w) := hc.comp_isClosedEmbedding
      ((Homeomorph.addRight a).isClosedEmbedding.comp (isClosedEmbedding_smul_left hw))
    exact HasCompactSupport.intro hs (fun r hr => by
      simp [hflux,image_eq_zero_of_notMem_tsupport hr])
  refine ⟨regular_of_compact hd hc a,integrable_pole hd.continuous hc a 2 (by decide),?_,?_⟩
  · intro w
    have hu : ContDiff ℝ 1 (ray a v w) :=
      hd.comp (f := fun t : ℝ => t • (w : Space) + a) (by fun_prop)
    have ht : ContDiff ℝ 1 (hflux (ray a v w)) := by unfold hflux; fun_prop
    exact ((ht.continuous_deriv le_rfl).integrable_of_hasCompactSupport (hf w).deriv).integrableOn
  · intro w
    exact (hf w).is_zero_at_infty.mono_left atTop_le_cocompact

private theorem partial_kin {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasureSpace F] [MeasureSpace G]
    [BorelSpace F] [BorelSpace G] [SecondCountableTopology F] [SecondCountableTopology G]
    [IsFiniteMeasureOnCompacts (volume : Measure F)]
    [IsFiniteMeasureOnCompacts (volume : Measure G)]
    (f : F × G → ℝ) (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun p : F × G => ‖fderiv ℝ (fun x => f (x,p.2)) p.1‖^2) := by
  let L := ContinuousLinearMap.inl ℝ F G
  have eq : (fun p : F × G => ‖fderiv ℝ (fun x => f (x,p.2)) p.1‖^2) =
      fun p => ‖(fderiv ℝ f p).comp L‖^2 := by
    funext p
    have h1 := ((hd.differentiable one_ne_zero p).hasFDerivAt.comp p.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv
    exact congrArg (fun A : F →L[ℝ] ℝ => ‖A‖^2) h1
  rw [eq]
  have hcont : Continuous (fun p => ‖(fderiv ℝ f p).comp L‖^2) :=
    ((hd.continuous_fderiv one_ne_zero).clm_comp (continuous_const (y := L))).norm.pow _
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hc.fderiv ℝ)
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem Core.ins_kin (h : Core R u) (i : Fin (n+1)) :
    Integrable (fun p : Space × Config n => kin (slice u i p.2) p.1) (volume.prod volume) :=
  partial_kin (u ∘ insert i) (h.diff.comp (ins_diff i)) (h.ins_compact i)

private theorem Core.mass (h : Core R u) : Integrable (fun x => u x ^ 2) := by
  apply (h.diff.continuous.pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro h.compact
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem Core.slices (h : Core R u) (i : Fin (n+1)) :
    ∀ᵐ y, Slice (slice u i y) := by
  have hi : Integrable (fun p : Space × Config n => (u (insert i p))^2) (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm.integrable_comp_of_integrable h.mass
  filter_upwards [hi.prod_left_ae,(h.ins_kin i).prod_left_ae] with y hy hk
  have hd : ContDiff ℝ 1 (slice u i y) :=
    (h.diff.comp (ins_diff i)).comp (f := fun x : Space => (x,y)) (by fun_prop)
  have hy' : Isometry (fun x : Space => (x,y)) := by
    apply Isometry.of_dist_eq
    intro x z
    simp [Prod.dist_eq]
  have hc : HasCompactSupport (slice u i y) :=
    (h.ins_compact i).comp_isClosedEmbedding hy'.isClosedEmbedding
  refine ⟨hardy_of_compact hd hc,hy,hk,fun a => ?_⟩
  simpa only [attraction,pow_one] using! integrable_pole hd.continuous hc a 1 (by decide)

theorem Core.toTrial (h : Core R u) (hn : (∫ x, u x ^ 2) = 1)
    (spin : Fin (n+1) → Bool) : Trial spin u := by
  refine ⟨fun i j hij _ => h.exchange i j hij, h.mass, hn, h.slices,
    fun i => (h.ins_kin i).integral_prod_right, ?_, h.pairs⟩
  intro i a
  have hi : Integrable (fun p : Space × Config n => (u (insert i p))^2) (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm.integrable_comp_of_integrable h.mass
  have hm : StronglyMeasurable (fun p : Space × Config n => u (insert i p)^2 / ‖p.1-a‖) :=
    (((h.diff.continuous.comp (ins_diff i).continuous).pow 2).measurable.div
      (continuous_fst.sub continuous_const).norm.measurable).stronglyMeasurable
  apply ((h.ins_kin i).integral_prod_right.add hi.integral_prod_right).mono'
    hm.integral_prod_left'.aestronglyMeasurable
  filter_upwards [h.slices i] with y hy
  change ‖∫ x, attraction a (slice u i y) x‖ ≤
    (∫ x, kin (slice u i y) x) + (∫ x, slice u i y x ^ 2)
  have hp : 0 ≤ ∫ x, attraction a (slice u i y) x :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  linarith [coulomb_bound (hy.reg a).toRegularAt hy.mass hy.kinetic (hy.potential a) 1]

theorem Core.normalize_scalar (h : Core R u) {x : Config (n+1)} (hx : u x ≠ 0)
    (spin : Fin (n+1) → Bool) :
    ∃ c : ℝ, Trial spin (fun y => c * u y) ∧ Core R (fun y => c * u y) := by
  have hM : 0 < ∫ y, u y ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (x := x) (h.diff.continuous.pow _)
      h.mass (fun _ => sq_nonneg _) (by simp [hx])
  let c := (Real.sqrt (∫ y, u y ^ 2))⁻¹
  let v := fun y => c * u y
  have hv : Core R v := by
    refine ⟨contDiff_const.mul h.diff,?_,?_,?_⟩
    · apply HasCompactSupport.intro h.compact
      intro y hy
      simp [v,image_eq_zero_of_notMem_tsupport hy]
    · exact (tsupport_mul_subset_right (f := fun _ => c) (g := u)).trans h.away
    · intro i j he y; simp [v,h.exchange i j he y]
  refine ⟨c,hv.toTrial ?_ spin,hv⟩
  simp only [v,c,mul_pow,inv_pow,Real.sq_sqrt hM.le,integral_const_mul,inv_mul_cancel₀ hM.ne']

theorem Core.normalize (h : Core R u) {x : Config (n+1)} (hx : u x = 1)
    (spin : Fin (n+1) → Bool) :
    ∃ v, Trial spin v ∧ Core R v ∧ tsupport v ⊆ tsupport u := by
  obtain ⟨c,ht,hc⟩ := h.normalize_scalar (x := x) (by simp [hx]) spin
  exact ⟨_,ht,hc,tsupport_mul_subset_right (f := fun _ => c) (g := u)⟩

theorem trial_exists (R : Nuclei m) (spin : Fin (n+1) → Bool) :
    ∃ u, Trial spin u := by
  obtain ⟨u,h,x,hx⟩ := core_exists R (n+1)
  obtain ⟨v,hv,_⟩ := h.normalize hx spin
  exact ⟨v,hv⟩

theorem surface_exists (R : Nuclei m) (h : Injective R.pos) (spin : Fin (n+1) → Bool) :
    ∃! v, BO R spin v := by
  obtain ⟨u,hu⟩ := trial_exists R spin
  let A := energy R '' {v | Trial spin v}
  have hne : A.Nonempty := ⟨_,u,hu,rfl⟩
  have hb : BddBelow A := by
    refine ⟨R.repulsion - ((n:ℝ)+1) * R.total^2 / 2, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact energy_lower R hv
  have hi := isGLB_csInf hne hb
  exact ⟨sInf A,⟨h,⟨_,hu⟩,hi⟩,fun _ hv => hv.2.2.unique hi⟩

end ShapeAnalysis.Schrodinger
