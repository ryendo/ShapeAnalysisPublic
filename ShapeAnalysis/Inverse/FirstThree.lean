import ShapeAnalysis.Inverse.LocalRecovery
import ShapeAnalysis.Inverse.RecoveryOn

/-! Recovering the scale as well as the two base-preserving parameters. -/
noncomputable section
open Filter Topology
namespace ShapeAnalysis.Triangle

def scaledVary (T : Triangle) (p : Plane × Set.Ioi (0 : ℝ)) : Triangle :=
  (T.vary p.1).scale p.2.val p.2.property

/-- All positive scales are allowed. Only the two shape parameters are restricted. -/
def FirstThreeRecovery (T : Triangle) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ w in 𝓝 T.firstThree,
    ∃! p : Plane × Set.Ioi (0 : ℝ), ‖p.1‖ < r ∧ (T.scaledVary p).firstThree = w

def normalizeData (w : ℝ × ℝ × ℝ) := (w.2.1 / w.1, w.2.2 / w.1)

theorem data_scale (U : Triangle) (s : Set.Ioi (0 : ℝ)) :
    normalizeData (U.scale s.val s.property).firstThree = U.ratios := by
  have hs : 0 < s.val := s.property
  change normalizeData (U.scale s.val hs).firstThree = U.ratios
  simp only [firstThree,eigenvalue_scale,normalizeData,ratios]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hs.ne'),div_div_div_cancel_right₀ (pow_ne_zero 2 hs.ne')]

private theorem data_ext {w v : ℝ × ℝ × ℝ} (he : w.1 = v.1) (hp : 0 < v.1)
    (hn : normalizeData w = normalizeData v) : w = v := by
  unfold normalizeData at hn
  rw [he] at hn
  exact Prod.ext he (Prod.ext ((div_left_inj' hp.ne').mp (congrArg Prod.fst hn))
    ((div_left_inj' hp.ne').mp (congrArg Prod.snd hn)))

/-- Once the ratios determine the shape in a chart, the first component
determines the positive dilation without any additional restriction. -/
theorem recover_dilation {T : Triangle} {w : ℝ × ℝ × ℝ} {P : Plane → Prop}
    (hpos : 0 < w.1) (hw : ∃! z, P z ∧ T.ratioMap z = normalizeData w) :
    ∃! p : Plane × Set.Ioi (0 : ℝ), P p.1 ∧ (T.scaledVary p).firstThree = w := by
  obtain ⟨z,⟨hz,hd⟩,hu⟩ := hw
  let U := T.vary z
  have hl := U.eigenvalue_pos 1
  let s : Set.Ioi (0 : ℝ) :=
    ⟨Real.sqrt (U.eigenvalue 1 / w.1), Real.sqrt_pos.mpr (div_pos hl hpos)⟩
  have hs : 0 < s.val := s.property
  have hv : (U.scale s.val hs).eigenvalue 1 = w.1 := by
    rw [eigenvalue_scale,show s.val ^ 2 = U.eigenvalue 1 / w.1 from
      Real.sq_sqrt (div_pos hl hpos).le]
    field_simp
  refine ⟨(z,s),⟨hz,data_ext hv hpos ((data_scale U s).trans hd)⟩,?_⟩
  rintro ⟨y,c⟩ ⟨hy,hy'⟩
  change ((T.vary y).scale c.val c.property).firstThree = w at hy'
  have hyz := hu y ⟨hy,(data_scale (T.vary y) c).symm.trans (congrArg normalizeData hy')⟩
  subst y
  exact Prod.ext rfl (U.recover_scale 1 ((congrArg Prod.fst hy').trans hv.symm))

theorem recover_firstThree {T : Triangle} (h : LocalRecovery T.ratioMap) : T.FirstThreeRecovery := by
  obtain ⟨r,_,hr,hr',_,_,ha⟩ := h
  have he : T.ratioMap 0 = normalizeData T.firstThree := by rw [ratioMap,vary_zero]; rfl
  rw [he] at ha
  have hp : 0 < T.firstThree.1 := T.eigenvalue_pos 1
  have hc : ContinuousAt normalizeData T.firstThree :=
    ((continuousAt_snd.fst).div continuousAt_fst hp.ne').prodMk
      ((continuousAt_snd.snd).div continuousAt_fst hp.ne')
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [hc.eventually ha,
    (continuous_fst.continuousAt (x := T.firstThree)).eventually (lt_mem_nhds hp)]
    with w hw hpos
  change 0 < w.1 at hpos
  exact recover_dilation hpos hw

theorem data_error {a b A B L δ R η : ℝ} (hL : 0 < L) (hb : L ≤ b)
    (hp : 0 < B) (hR : |A/B| ≤ R) (hx : dist a A ≤ δ) (hy : dist b B ≤ δ)
    (he : 0 ≤ η) (hr : (1+R)*δ ≤ η*L) : dist (a/b) (A/B) ≤ η := by
  rw [Real.dist_eq] at hx hy
  have hpos := hL.trans_le hb
  rw [Real.dist_eq,show a/b-A/B = ((a-A)-(A/B)*(b-B))/b by field_simp; ring,
    abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  refine (add_le_add hx (mul_le_mul hR hy (abs_nonneg _) ((abs_nonneg _).trans hR))).trans ?_
  rw [add_mul,one_mul] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left hb he)

theorem normalized_near {T : Triangle} {L R δ η : ℝ}
    (hl : L ≤ T.eigenvalue 1) (hu : T.ratios.1 ≤ R) (hv : T.ratios.2 ≤ R)
    (hL : 0 < L-δ) (hs : 0 ≤ η) (he : (1+R)*δ ≤ η*(L-δ))
    {w : ℝ × ℝ × ℝ} (hw : dist w T.firstThree ≤ δ) :
    L-δ ≤ w.1 ∧ dist (normalizeData w) T.ratios ≤ η := by
  rw [firstThree,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at hw
  have hp := T.eigenvalue_pos 1
  have h₁ := hw.1
  rw [Real.dist_eq] at h₁
  have hb : L-δ ≤ w.1 := by linarith [(abs_le.mp h₁).1]
  refine ⟨hb,?_⟩
  rw [ratios,normalizeData,Prod.dist_eq]
  have ub (k) (hk : T.eigenvalue k / T.eigenvalue 1 ≤ R) :
      |T.eigenvalue k / T.eigenvalue 1| ≤ R := by
    rw [abs_of_pos (div_pos (T.eigenvalue_pos k) hp)]
    exact hk
  exact max_le (data_error hL hb hp (ub 2 hu) hw.2.1 hw.1 hs he)
    (data_error hL hb hp (ub 3 hv) hw.2.2 hw.1 hs he)

/-- An explicit observation radius for all three eigenvalues, in the maximum norm. -/
theorem solve_three {T : Triangle} {r m L R δ : ℝ} (h : RecoveryOn T.ratioMap r m)
    (hl : L ≤ T.eigenvalue 1) (hu : T.ratios.1 ≤ R) (hv : T.ratios.2 ≤ R)
    (hL : 0 < L-δ) (he : (1+R)*δ ≤ (m*r)*(L-δ))
    {w : ℝ × ℝ × ℝ} (hw : dist w T.firstThree ≤ δ) :
    ∃! p : Plane × Set.Ioi (0 : ℝ), ‖p.1‖ ≤ r ∧ (T.scaledVary p).firstThree = w := by
  obtain ⟨h₁,h₂⟩ := normalized_near hl hu hv hL (mul_pos h.margin h.radius).le he hw
  apply recover_dilation (P := fun z => ‖z‖ ≤ r) (hL.trans_le h₁)
  apply h.solve
  rwa [ratioMap,vary_zero]

end ShapeAnalysis.Triangle
