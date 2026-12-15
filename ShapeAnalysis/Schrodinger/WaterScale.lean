import ShapeAnalysis.Schrodinger.Dilation
import ShapeAnalysis.Schrodinger.WaterSymmetry
import ShapeAnalysis.Schrodinger.NuclearAngle

/-! Nuclear scale as a parameter of a variational eigenvalue problem.
Only normalized ten-electron states from the original domain occur. -/

noncomputable section
open Set ShapeAnalysis.Schrodinger.Dilation
namespace ShapeAnalysis.Schrodinger.Water

/-- Both lengths scale by r while the nuclear angle stays fixed. -/
def scale (r : ℝ) (x : Space) : Space := !₂[r*x 0, r*x 1, x 2]

variable {r : ℝ} {x : Space} {u : Wave 10}

theorem scale_valid (hr : 0 < r) (hx : x ∈ shapes) : scale r x ∈ shapes := by
  exact ⟨mul_pos hr hx.1,mul_pos hr hx.2.1,hx.2.2.1,
    fun e he => hx.2.2.2 e (mul_left_cancel₀ hr.ne' he)⟩

theorem scale_one (x : Space) : scale 1 x = x := by
  ext i
  fin_cases i <;> simp [scale]

theorem scale_scale (a b : ℝ) (x : Space) : scale a (scale b x) = scale (a*b) x := by
  ext i
  fin_cases i <;> simp [scale,mul_assoc]

theorem angle_scale (hr : 0 < r) (hx : x ∈ shapes) : bondAngle (scale r x) = bondAngle x := by
  rw [bondAngle_eq (scale_valid hr hx),bondAngle_eq hx]
  rfl

private theorem positions (r : ℝ) (x : Space) (j : Fin 3) :
    r • (system x).pos j = (system (scale r x)).pos j := by
  ext i
  fin_cases i <;> fin_cases j <;> simp [system,scale,mul_assoc]

/-- Expectation of all Coulomb terms including nuclear repulsion. -/
def W (x : Space) (u : Wave 10) := energy (system x) u - T u

theorem dilated (hr : 0 < r) (x : Space) (h : Trial spin u) :
    energy (system (scale r x)) (state r⁻¹ u) = r⁻¹^2*T u + r⁻¹*W x u := by
  have hp (j : Fin 3) : r⁻¹ • (system (scale r x)).pos j = (system x).pos j := by
    rw [← positions,inv_smul_smul₀ hr.ne']
  exact scale_energy (inv_pos.mpr hr) h hp rfl

/-- Exact affine pencil for the rescaled spectral bottom. The equality of
greatest lower bounds uses the inverse change of electronic coordinates. -/
theorem scale_pencil (hr : 0 < r) (hx : x ∈ shapes) :
    IsGLB ((fun v => T v + r*W x v) '' {v | Trial spin v})
      (r^2 * value (scale r x)) := by
  have hv := value_spec (scale_valid hr hx)
  have hr2 := sq_pos_of_pos hr
  have he (v) (h : Trial spin v) :
      r^2 * energy (system (scale r x)) (state r⁻¹ v) = T v + r*W x v := by
    rw [dilated hr x h]
    field_simp
  constructor
  · rintro _ ⟨v,hv',rfl⟩
    dsimp only
    rw [← he v hv']
    exact mul_le_mul_of_nonneg_left (BO.upper _ hv (trial (inv_pos.mpr hr) hv')) hr2.le
  · intro y hy
    rw [← div_le_iff₀' hr2]
    apply hv.2.2.2
    rintro _ ⟨v,hv',rfl⟩
    have h := trial hr hv'
    have hi := hy (show T (state r v) + r*W x (state r v) ∈ _ from ⟨_,h,rfl⟩)
    rw [← he _ h,show state r⁻¹ (state r v) = v by
      simpa only [inv_inv] using undo (inv_ne_zero hr.ne') v] at hi
    exact (div_le_iff₀' hr2).mpr hi

/-- Concavity in the common length for all ratios and angles, with no
simplicity or differentiability requirement on the spectral bottom. -/
theorem scale_concave (hx : x ∈ shapes) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun r => r^2 * value (scale r x)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro a ha b hb p q hp hq he
  have hc := (convex_Ioi (0:ℝ) (𝕜 := ℝ)) ha hb hp hq he
  simp only [smul_eq_mul, mem_Ioi] at ha hb hc ⊢
  apply (scale_pencil hc hx).2
  rintro _ ⟨v,hv,rfl⟩
  have h1 := (scale_pencil ha hx).1 (show T v + a*W x v ∈ _ from ⟨_,hv,rfl⟩)
  have h2 := (scale_pencil hb hx).1 (show T v + b*W x v ∈ _ from ⟨_,hv,rfl⟩)
  linarith only [mul_le_mul_of_nonneg_left h1 hp,mul_le_mul_of_nonneg_left h2 hq,
    congrArg (fun z => z*T v) he]

/-- Two endpoint lower bounds exclude a whole interval of radii. The
additional margin is quadratic in the step, even at a crossing. -/
theorem scale_interval (hx : x ∈ shapes) {a b K : ℝ} (ha : 0 < a) (hab : a < b)
    (hk : 0 ≤ K) (hr : r ∈ Icc a b)
    (h1 : K*(b-a)^2/4 < a^2*(value (scale a x)+K))
    (h2 : K*(b-a)^2/4 < b^2*(value (scale b x)+K)) :
    -K < value (scale r x) := by
  have hb := ha.trans hab
  have hp := ha.trans_le hr.1
  let p := (b-r)/(b-a)
  let q := (r-a)/(b-a)
  have hp' : 0 ≤ p := div_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hab.le)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hab.le)
  have hba := sub_pos.mpr hab
  have he : p+q = 1 := by unfold p q; field_simp; ring
  have hr' : p*a + q*b = r := by unfold p q; field_simp; ring
  have hc := (scale_concave hx).2 (mem_Ioi.mpr ha) (mem_Ioi.mpr hb) hp' hq he
  simp only [smul_eq_mul,hr'] at hc
  have hs : p*a^2 + q*b^2 = r^2 + (r-a)*(b-r) := by unfold p q; field_simp; ring
  have hi : K*(b-a)^2/4 < p*(a^2*(value (scale a x)+K)) + q*(b^2*(value (scale b x)+K)) := by
    rcases hp'.eq_or_lt with h|h
    · rw [← h,zero_add] at he
      simpa only [← h,he,zero_mul,zero_add,one_mul] using h2
    · linarith only [mul_lt_mul_of_pos_left h1 h,mul_le_mul_of_nonneg_left h2.le hq,
        congrArg (fun t => t*(K*(b-a)^2/4)) he]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
  linarith only [hi,hc,congrArg (fun t => K*t) hs,mul_nonneg hk (sq_nonneg (2*r-a-b))]

end ShapeAnalysis.Schrodinger.Water
