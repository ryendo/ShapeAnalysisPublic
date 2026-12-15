import ShapeAnalysis.Schrodinger.WaterScreening

/-! Compare two nuclear geometries and reoptimize the common length.
The change of the electronic potential costs at most eight times the
kinetic energy times the charge-weighted nuclear displacement. Choosing
the scale cancels this kinetic term before taking the infimum. -/

noncomputable section
open MeasureTheory Set ShapeAnalysis.Schrodinger.Dilation
namespace ShapeAnalysis.Schrodinger.Water

variable {x y : Space} {u : Wave 10}

private theorem one_move (x y : Space) {v : Space → ℝ} (h : Slice v) :
    oneBody (system y) v - oneBody (system x) v ≤
      8 * displacement (system x) (system y) * half v := by
  let R := system x
  let S := system y
  have ht (j : Fin 3) : R.charge j * (∫ z, attraction (R.pos j) v z) -
      R.charge j * (∫ z, attraction (S.pos j) v z) ≤
      R.charge j * ‖R.pos j - S.pos j‖ * (4 * ∫ z, kin v z) := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (shifted_attraction (h.reg _) (h.reg _)
      (h.potential _) (h.potential _) h.kinetic) (R.nonneg j)).trans_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => ht j
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hs
  change oneBody S v - oneBody R v ≤ 8 * displacement R S * half v
  unfold oneBody displacement half
  rw [show S.charge = R.charge from rfl]
  linarith only [hs]

theorem potential_move (x y : Space) (hu : Trial spin u) :
    W y u - W x u ≤ (system y).repulsion - (system x).repulsion +
      8 * displacement (system x) (system y) * T u := by
  have h (i : Fin 10) : (∫ z, oneBody (system y) (slice u i z)) -
      (∫ z, oneBody (system x) (slice u i z)) ≤
      8 * displacement (system x) (system y) * (∫ z, half (slice u i z)) := by
    have hk : Integrable (fun z => half (slice u i z)) := (hu.kfinite i).div_const _
    rw [← integral_sub (hu.finite _ _) (hu.finite _ _),← integral_const_mul]
    exact integral_mono_ae ((hu.finite _ _).sub (hu.finite _ _)) (hk.const_mul _)
      ((hu.regular i).mono fun _ hv => one_move x y hv)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  unfold W energy T
  linarith only [hs]

/-- A trial comparison that needs neither an attaining ground state nor
differentiability of the potential surface at either configuration. -/
theorem move_scale (hx : x ∈ shapes) (hy : y ∈ shapes) {d : ℝ}
    (hd : displacement (system x) (system y) ≤ d) (hp : 0 < 1 - 8*d) :
    value (scale (1-8*d)⁻¹ y) ≤ (1-8*d) * (value x + (system y).repulsion - (system x).repulsion) := by
  let c := 1 - 8*d
  have hc : 0 < c := hp
  rw [← div_le_iff₀' hp,le_sub_iff_add_le,← sub_le_iff_le_add]
  apply (value_spec hx).2.2.2
  rintro _ ⟨v,hv,rfl⟩
  rw [sub_le_iff_le_add,← le_sub_iff_add_le,div_le_iff₀' hp]
  have hi := inv_pos.mpr hc
  have h := BO.upper _ (value_spec (scale_valid hi hy)) (trial (inv_pos.mpr hi) hv)
  rw [dilated hi y hv,inv_inv] at h
  have hw : c*T v + W y v ≤
      energy (system x) v + (system y).repulsion - (system x).repulsion := by
    have he := potential_move x y hv
    unfold W at he ⊢
    unfold c
    linarith only [he,mul_le_mul_of_nonneg_right hd (T_nonneg v)]
  exact h.trans (by rw [sq,mul_assoc,← mul_add]; exact mul_le_mul_of_nonneg_left hw hc.le)

end ShapeAnalysis.Schrodinger.Water
