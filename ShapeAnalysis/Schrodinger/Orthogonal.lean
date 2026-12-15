import ShapeAnalysis.Schrodinger.Molecule

/-! Orthogonal changes of all electron coordinates preserve the common
trial space, including the slice conditions at arbitrary centers. -/
noncomputable section
open MeasureTheory Set Function
namespace ShapeAnalysis.Schrodinger

abbrev OrthogonalMap := Space ≃ₗᵢ[ℝ] Space

variable (O : OrthogonalMap) {v : Space → ℝ}

theorem pull_kin (h : Slice v) :
    kin (v ∘ O) = kin v ∘ O := by
  funext x
  obtain ⟨a,ha⟩ := exists_ne (O x)
  have hd := (h.reg a).diff (O x) ha.symm
  unfold kin
  rw [(hd.hasFDerivAt.comp x O.hasFDerivAt).fderiv]
  exact congrArg (fun t : ℝ => t^2)
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (fderiv ℝ v (O x)) O)

theorem pull_attraction (a : Space) :
    attraction a (v ∘ O) = attraction (O a) v ∘ O := by
  funext x
  simp [attraction,← map_sub]

theorem Slice.pull (h : Slice v) : Slice (v ∘ O) := by
  refine ⟨fun a => ?_,O.measurePreserving.integrable_comp_of_integrable h.mass,?_,?_⟩
  · let rot := fun w : Direction => (⟨O w,by simp⟩ : Direction)
    have eq (w : Direction) : ray a (v ∘ O) w = ray (O a) v (rot w) := by
      funext r
      simp [ray,rot]
    have ha := h.reg (O a)
    refine ⟨⟨fun x hx => (ha.diff _ (O.injective.ne hx)).comp x O.hasFDerivAt.differentiableAt,
      ha.cont.comp O.continuous.continuousAt,?_,?_⟩,?_,?_,?_⟩
    · intro w; rw [eq]; exact ha.tail _
    · intro w; rw [eq]; exact ha.integrable _
    · have he : inverseSquare a (v ∘ O) = inverseSquare (O a) v ∘ O := by
        funext x
        simp [inverseSquare,← map_sub]
      rw [he]
      exact O.measurePreserving.integrable_comp_of_integrable ha.square
    · intro w; rw [eq]; exact ha.radial _
    · intro w; rw [eq]; exact ha.limit _
  · rw [pull_kin O h]
    exact O.measurePreserving.integrable_comp_of_integrable h.kinetic
  · intro a
    rw [pull_attraction]
    exact O.measurePreserving.integrable_comp_of_integrable (h.potential _)

def allElectrons (n : ℕ) : Config n ≃ᵐ Config n :=
  MeasurableEquiv.piCongrRight (fun _ => O.toMeasurableEquiv)

theorem all_preserving (n : ℕ) : MeasurePreserving (allElectrons O n) :=
  volume_preserving_pi (f := fun _ : Fin n => (O : Space → Space)) fun _ => O.measurePreserving

variable {n m : ℕ} {u : Wave (n+1)} {spin : Fin (n+1) → Bool}

theorem pull_slice (i : Fin (n+1)) (y : Config n) :
    slice (u ∘ allElectrons O (n+1)) i y = slice u i (allElectrons O n y) ∘ O := by
  funext x
  apply congrArg u
  funext j
  change O (((MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm (x,y)) j) =
    ((MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm (O x,allElectrons O n y)) j
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk]
  cases j using Fin.succAboveCases i <;> simp
  rfl

theorem pull_pairs : pairDensity (u ∘ allElectrons O (n+1)) =
    pairDensity u ∘ allElectrons O (n+1) := by
  funext x
  have he (i j) : ‖allElectrons O (n+1) x i - allElectrons O (n+1) x j‖ = ‖x i - x j‖ := by
    change ‖O (x i) - O (x j)‖ = _
    rw [← map_sub,O.norm_map]
  simp [pairDensity,he]

theorem Trial.pull (h : Trial spin u) : Trial spin (u ∘ allElectrons O (n+1)) := by
  have ht := all_preserving O n
  have hp := all_preserving O (n+1)
  refine ⟨fun i j hij hs x => h.exchange i j hij hs (allElectrons O (n+1) x),
    hp.integrable_comp_of_integrable h.mass,(hp.integral_comp' (fun x => u x ^ 2)).trans h.unit,
    ?_,?_,?_,?_⟩
  · intro i
    filter_upwards [ht.quasiMeasurePreserving.ae (h.regular i)] with y hy
    rw [pull_slice]
    exact hy.pull O
  · intro i
    apply (ht.integrable_comp_of_integrable (h.kfinite i)).congr
    filter_upwards [ht.quasiMeasurePreserving.ae (h.regular i)] with y hy
    rw [pull_slice,pull_kin O hy]
    exact (O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding
      (kin (slice u i (allElectrons O n y)))).symm
  · intro i a
    apply (ht.integrable_comp_of_integrable (h.pfinite i (O a))).congr
    filter_upwards with y
    rw [pull_slice,pull_attraction]
    exact (O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding
      (attraction (O a) (slice u i (allElectrons O n y)))).symm
  · rw [pull_pairs]
    exact hp.integrable_comp_of_integrable h.pairs

/-- The isometry sends the new centers to the old centers, relabelled by π. -/
theorem energy_pull (R S : Nuclei m) (π : Equiv.Perm (Fin m))
    (pos : ∀ i, O (S.pos i) = R.pos (π i))
    (charge : ∀ i, S.charge i = R.charge (π i))
    (rep : S.repulsion = R.repulsion) (h : Trial spin u) :
    energy S (u ∘ allElectrons O (n+1)) = energy R u := by
  have one {v : Space → ℝ} (hv : Slice v) : oneBody S (v ∘ O) = oneBody R v := by
    have he (g : Space → ℝ) := O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding g
    have hk : (∫ x, kin (v ∘ O) x) = ∫ x, kin v x := by
      rw [pull_kin O hv]
      exact he (kin v)
    have hp (i) : S.charge i * (∫ x, attraction (S.pos i) (v ∘ O) x) =
        R.charge (π i) * (∫ x, attraction (R.pos (π i)) v x) := by
      rw [charge,pull_attraction,pos]
      exact congrArg (R.charge (π i) * ·) (he (attraction (R.pos (π i)) v))
    unfold oneBody
    rw [hk, Finset.sum_congr rfl (fun i _ => hp i),
      Equiv.sum_comp π (fun j => R.charge j * (∫ x, attraction (R.pos j) v x))]
  have hi (i) : (∫ y, oneBody S (slice (u ∘ allElectrons O (n+1)) i y)) =
      ∫ y, oneBody R (slice u i y) := by
    rw [← (all_preserving O n).integral_comp' (fun y => oneBody R (slice u i y))]
    apply integral_congr_ae
    filter_upwards [(all_preserving O n).quasiMeasurePreserving.ae (h.regular i)] with y hy
    rw [pull_slice]
    exact one hy
  unfold energy
  rw [rep,pull_pairs,Finset.sum_congr rfl (fun i _ => hi i)]
  exact congrArg (fun t => _ + t + R.repulsion)
    ((all_preserving O (n+1)).integral_comp' (pairDensity u))

end ShapeAnalysis.Schrodinger
