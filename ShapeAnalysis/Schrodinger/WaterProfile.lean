import ShapeAnalysis.Schrodinger.WaterScale

/-! Optimize out the nuclear scale on a whole ray of shapes. No
attainment of the electronic infimum or binding at infinity is assumed. -/

noncomputable section
open Set Filter ShapeAnalysis.Schrodinger.Dilation
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

def gain (x : Space) (u : Wave 10) := (max 0 (-W x u))^2 / (4*T u)

def strength (x : Space) := sSup (gain x '' {u | Trial spin u})

variable {x : Space} {u : Wave 10} {r b : ℝ}

theorem gain_nonneg (x : Space) (u : Wave 10) : 0 ≤ gain x u :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (T_nonneg u))

theorem optimal_inverse (x : Space) (hu : Trial spin u) (hw : W x u < 0) :
    let c := -W x u / (2*T u)
    0 < c ∧ c^2*T u + c*W x u = -gain x u := by
  have ht := T_pos hu
  dsimp only
  rw [gain,max_eq_right (neg_nonneg.mpr hw.le)]
  constructor
  · exact div_pos (neg_pos.mpr hw) (by positivity)
  · field_simp
    ring

/-- Infimum over inverse lengths, including the case of escape to infinity. -/
theorem gain_iff (x : Space) (hu : Trial spin u) :
    gain x u ≤ -b ↔ ∀ c : ℝ, 0 < c → b ≤ c^2*T u + c*W x u := by
  have ht := T_pos hu
  constructor
  · intro hb c hc
    rcases le_or_gt 0 (W x u) with hw|hw
    · have h0 := (gain_nonneg x u).trans hb
      linarith only [h0,mul_nonneg (sq_nonneg c) ht.le,mul_nonneg hc.le hw]
    · rw [gain,max_eq_right (neg_nonneg.mpr hw.le),div_le_iff₀ (by positivity)] at hb
      apply le_of_mul_le_mul_left _ (show 0 < 4*T u by positivity)
      linarith only [hb,sq_nonneg (2*c*T u + W x u)]
  · intro hb
    rcases le_or_gt 0 (W x u) with hw|hw
    · have h : Tendsto (fun c : ℝ => c^2*T u + c*W x u) (𝓝[>] 0) (𝓝 0) := by
        have he : Continuous (fun c : ℝ => c^2*T u + c*W x u) := by fun_prop
        simpa using (he.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
      have hn : b ≤ 0 := ge_of_tendsto h (eventually_mem_nhdsWithin.mono hb)
      simp [gain,max_eq_left (neg_nonpos.mpr hw),hn]
    · obtain ⟨hp,he⟩ := optimal_inverse x hu hw
      have h := hb _ hp
      linarith only [h,he]

/-- A lower bound on a whole ray is equivalent to an inequality on the
kinetic and Coulomb forms at just one geometry. -/
theorem ray_lower_iff (hx : x ∈ shapes) :
    (∀ r : ℝ, 0 < r → b ≤ value (scale r x)) ↔
      ∀ u, Trial spin u → gain x u ≤ -b := by
  constructor
  · intro h u hu
    rw [gain_iff x hu]
    intro c hc
    have hi := BO.upper _ (value_spec (scale_valid (inv_pos.mpr hc) hx))
      (trial (inv_pos.mpr (inv_pos.mpr hc)) hu)
    rw [dilated (inv_pos.mpr hc) x hu,inv_inv] at hi
    exact (h _ (inv_pos.mpr hc)).trans hi
  · intro h r hr
    apply (value_spec (scale_valid hr hx)).2.2.2
    rintro _ ⟨v,hv,rfl⟩
    have hv' := trial hr hv
    have hi := (gain_iff x hv').mp (h _ hv') _ (inv_pos.mpr hr)
    rw [← dilated hr x hv',show state r⁻¹ (state r v) = v by
      simpa only [inv_inv] using undo (inv_ne_zero hr.ne') v] at hi
    exact hi

theorem lower (hx : x ∈ shapes) : -500 ≤ value x := by
  have h := repulsion_bound (value_spec hx)
  have hn : 0 ≤ (system x).repulsion := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => div_nonneg
      (mul_nonneg ((system x).nonneg i) ((system x).nonneg j)) (norm_nonneg _)
  linarith

theorem strength_spec (hx : x ∈ shapes) :
    IsLUB (gain x '' {u | Trial spin u}) (strength x) ∧ strength x ∈ Icc 0 500 := by
  obtain ⟨u,hu⟩ := (value_spec hx).2.1
  have hn : (gain x '' {u | Trial spin u}).Nonempty := ⟨_,u,hu,rfl⟩
  have hb : (500:ℝ) ∈ upperBounds (gain x '' {u | Trial spin u}) := by
    rintro _ ⟨v,hv,rfl⟩
    have h := (ray_lower_iff hx).mp (fun _ hr => lower (scale_valid hr hx)) v hv
    simpa using h
  have hl := isLUB_csSup hn ⟨_,hb⟩
  exact ⟨hl,(gain_nonneg x u).trans (hl.1 ⟨_,hu,rfl⟩),hl.2 hb⟩

theorem ray_infimum (hx : x ∈ shapes) :
    IsGLB ((fun r => value (scale r x)) '' Ioi (0:ℝ)) (-strength x) := by
  rw [isGLB_iff_le_iff]
  intro b
  rw [show (b ≤ -strength x) ↔ strength x ≤ -b by constructor <;> intro h <;> linarith,isLUB_iff_le_iff.mp (strength_spec hx).1]
  constructor
  · rintro h _ ⟨r,hr,rfl⟩
    exact (ray_lower_iff hx).mpr (fun v hv => h ⟨_,hv,rfl⟩) r hr
  · rintro h _ ⟨v,hv,rfl⟩
    exact (ray_lower_iff hx).mp (fun r hr => h ⟨r,hr,rfl⟩) v hv

theorem strength_le (hx : x ∈ shapes) :
    strength x ≤ b ↔ ∀ v, Trial spin v → (max 0 (-W x v))^2 ≤ 4*T v*b := by
  rw [isLUB_iff_le_iff.mp (strength_spec hx).1]
  constructor
  · intro h v hv
    exact (div_le_iff₀' (mul_pos (by norm_num) (T_pos hv))).mp (h (show gain x v ∈ _ from
      ⟨v,hv,rfl⟩))
  · rintro h _ ⟨v,hv,rfl⟩
    exact (div_le_iff₀' (mul_pos (by norm_num) (T_pos hv))).mpr (h v hv)

end ShapeAnalysis.Schrodinger.Water
