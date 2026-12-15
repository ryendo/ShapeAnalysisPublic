import ShapeAnalysis.Optimization.FixedArea

/-! Existence and quantitative localization for the fixed-area right-triangle problem. -/
noncomputable section
open Set Filter Topology SpectralGeometry
namespace ShapeAnalysis.FEM.RightTriangles

def ratio (s t : Scales) := max ((s 0).val / (t 0).val) ((s 1).val / (t 1).val)

theorem scale_pos (s : Scales) (i : Fin 2) : 0 < (s i).val := (s i).property

theorem ratio_pos (s t) : 0 < ratio s t :=
  (div_pos (scale_pos s 0) (scale_pos t 0)).trans_le (le_max_left _ _)

@[simp] theorem ratio_self (s : Scales) : ratio s s = 1 := by
  rw [ratio, div_self (scale_pos _ _).ne', div_self (scale_pos _ _).ne', max_self]

theorem ratio_continuous : Continuous (fun p : Scales × Scales => ratio p.1 p.2) := by
  unfold ratio
  exact ((by fun_prop : Continuous (fun p : Scales × Scales => (p.1 0).val)).div
    (by fun_prop) (fun p => (scale_pos p.2 0).ne')).max
    ((by fun_prop : Continuous (fun p : Scales × Scales => (p.1 1).val)).div
      (by fun_prop) (fun p => (scale_pos p.2 1).ne'))

theorem comparison (s t : Scales) (k : SpectralIndex) :
    Triangle.eigenvalue (shape s) k ≤ ratio t s ^ 2 * Triangle.eigenvalue (shape t) k := by
  let e := (stretch s).symm.trans (stretch t)
  have h : e ⁻¹' Triangle.region (shape t) ⊆ Triangle.region (shape s) := by
    intro x hx
    rw [shape, Triangle.region_transform]
    rw [mem_preimage, shape, Triangle.region_transform] at hx
    obtain ⟨y,hy,he⟩ := hx
    have he' : y = (stretch s).symm x := (stretch t).injective he
    exact ⟨y, hy, by rw [he', ContinuousAffineEquiv.apply_symm_apply]⟩
  refine SpecGeo.level_affine_le _ _ e h (ratio_pos t s).le ?_ k
  intro v
  have hv : e.toAffineEquiv.linear v =
      WithLp.toLp 2 (fun i => ((t i).val / (s i).val) * v i) := by
    ext i
    change (t i).val * ((s i).val⁻¹ * v i) = ((t i).val / (s i).val) * v i
    rw [div_eq_mul_inv, mul_assoc]
  rw [hv]
  apply norm_bound (ratio_pos t s).le
  intro i
  refine ⟨(div_pos (scale_pos t i) (scale_pos s i)).le, ?_⟩
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- No simplicity or branch regularity is needed. -/
theorem continuous_level (k : SpectralIndex) :
    Continuous (fun s => Triangle.eigenvalue (shape s) k) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let L := fun t => Triangle.eigenvalue (shape t) k
  have ha : Continuous (fun t => ratio s t) := ratio_continuous.comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (fun t => ratio t s) := ratio_continuous.comp (continuous_id.prodMk continuous_const)
  have hlo : Tendsto (fun t => L s / ratio t s ^ 2) (𝓝 s) (𝓝 (L s)) := by
    simpa using! ((tendsto_const_nhds (x := L s)).div ((hb.tendsto s).pow 2)
      (pow_ne_zero 2 (ratio_pos s s).ne'))
  have hhi : Tendsto (fun t => ratio s t ^ 2 * L s) (𝓝 s) (𝓝 (L s)) := by
    simpa using! (((ha.tendsto s).pow 2).mul (tendsto_const_nhds (x := L s)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ (fun t => comparison t s k)
  intro t
  exact (div_le_iff₀ (pow_pos (ratio_pos t s) 2)).mpr
    ((comparison s t k).trans_eq (mul_comm _ _))

theorem compact_cell {a b : ℝ} (ha : 0 < a) : IsCompact (cell a b) := by
  let K : Set (Ioi (0:ℝ)) := {x | x.val ∈ Icc a b}
  have hk : IsCompact K := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' K = Icc a b := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, ha.trans_le hx.1⟩, hx, rfl⟩
    rw [he]
    exact isCompact_Icc
  exact isCompact_pi_infinite (s := fun _ : Fin 2 => K) (fun _ => hk)

/-- The infimum among independent axis stretches of area 9/2 is attained.
The last assertion bounds both scale factors of the witness. -/
theorem exists_minimizer :
    ∃ s ∈ fixed, IsMinOn first fixed s ∧ ∀ i, (s i).val ∈ Ioo (1/3:ℝ) 3 := by
  have hc : IsCompact (cell (1/3) 3 ∩ fixed) := by
    apply (compact_cell (by norm_num : (0:ℝ) < 1/3)).inter_right
    exact isClosed_eq (show Continuous factor by unfold factor; fun_prop) continuous_const
  have hu : unit ∈ cell (1/3) 3 ∩ fixed :=
    ⟨by intro i; change (1:ℝ) ∈ Icc (1/3) 3; norm_num, unit_fixed⟩
  obtain ⟨s,hs,hm⟩ := hc.exists_isMinOn ⟨unit,hu⟩
    (show Continuous first from continuous_level 1).continuousOn
  have hb := (isMinOn_iff.mp hm unit hu).trans unit_upper
  refine ⟨s, hs.2, isMinOn_iff.mpr ?_, localize_of_le hs.2 hb⟩
  intro t ht
  rcases le_total (first t) 8 with h|h
  · exact isMinOn_iff.mp hm t ⟨fun i => Ioo_subset_Icc_self (localize_of_le ht h i), ht⟩
  · exact hb.trans h

end ShapeAnalysis.FEM.RightTriangles
