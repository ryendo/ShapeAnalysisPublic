import ShapeAnalysis.Schrodinger.BondAngle

/-! Water is an asymmetric top. Take the observed b axis parallel to
the H–O–H bisector. The principal-axis condition implies equal lengths
in the three-mass model, even if these are initially independent. -/

noncomputable section
open Set Real
namespace ShapeAnalysis.Schrodinger.Water.Spectroscopy

/-- Centered product of two coordinates. In each coordinate the oxygen
is at zero and the two hydrogen positions are given in the same order.
The last term subtracts total mass times the product of centroid coordinates. -/
def moment (m M x y v w : ℝ) :=
  m*(x*v + y*w) - m^2*(x+y)*(v+w)/(M+2*m)

/-- In the molecular plane let the b direction bisect the two bonds.
The diagonal moments are taken about the a and b axes respectively,
and the product of inertia must vanish for the axes to be principal. -/
def Principal (u : ℝ) (x : Space) : Prop :=
  let φ := radians (bondAngle x) / 2
  let p := u*x 0 * sin φ
  let q := -(u*x 1 * sin φ)
  let z := u*x 0 * cos φ
  let w := u*x 1 * cos φ
  x ∈ shapes ∧ Aeq * moment mH mO z w z w = K ∧ Beq * moment mH mO p q p q = K ∧
    moment mH mO p q z w = 0

theorem cross {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (r s φ : ℝ) :
    (M+2*m) * moment m M (r*sin φ) (-(s*sin φ)) (r*cos φ) (s*cos φ) =
      m*(M+m)*(r+s)*sin φ*cos φ*(r-s) := by
  unfold moment
  field_simp
  ring

theorem lengths_eq {u : ℝ} (hu : 0 < u) {x : Space} (hx : Principal u x) :
    x 0 = x 1 := by
  obtain ⟨hx,hA,hB,hc⟩ := hx
  let φ := radians (bondAngle x) / 2
  have hs : sin φ ≠ 0 := by
    intro he
    unfold φ at he
    norm_num [moment,he,K] at hB
  have hz : cos φ ≠ 0 := by
    intro he
    unfold φ at he
    norm_num [moment,he,K] at hA
  have hm : 0 < mH := by norm_num [mH]
  have hM : 0 < mO := by norm_num [mO]
  have ht := cross hm hM (u*x 0) (u*x 1) φ
  rw [hc,mul_zero] at ht
  have hp := hx.1
  have hq := hx.2.1
  have hne : mH*(mO+mH)*(u*x 0+u*x 1)*sin φ*cos φ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) hs) hz
  exact mul_left_cancel₀ hu.ne' (sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hne))

theorem principal_iff {u : ℝ} (hu : 0 < u) {x : Space} :
    Principal u x ↔ Rotor u x := by
  have ma (z : ℝ) : moment mH mO z z z z = momentA mH mO z := by
    have hm : 0 < mH := by norm_num [mH]
    have hM : 0 < mO := by norm_num [mO]
    unfold moment momentA
    dsimp only
    field_simp
    ring
  have mb (p : ℝ) : moment mH mO p (-p) p (-p) = momentB mH p := by
    simp [moment,momentB]
    ring
  have mc (p z : ℝ) : moment mH mO p (-p) z z = 0 := by simp [moment]
  constructor
  · intro h
    have he := lengths_eq hu h
    obtain ⟨hx,hA,hB,_⟩ := h
    rw [← he,ma] at hA
    rw [← he,mb] at hB
    exact ⟨hx,he,hA,hB⟩
  · rintro ⟨hx,he,hA,hB⟩
    unfold Principal
    dsimp only
    rw [← he,ma,mb,mc]
    exact ⟨hx,hA,hB,rfl⟩

private theorem recover {u : ℝ} (hu : 0 < u) {x : Space} (hx : Principal u x) :
    bondAngle x = angle mH mO Aeq Beq ∧
    (u*x 0)^2 = K / (Beq*mH*(1-ratio mH mO Aeq Beq)) := by
  obtain ⟨hw,_,hA,hB⟩ := (principal_iff hu).mp hx
  have hm : 0 < mH := by norm_num [mH]
  have hM : 0 < mO := by norm_num [mO]
  have ha : 0 < Aeq := by norm_num [Aeq]
  have hb : 0 < Beq := by norm_num [Beq]
  have ht : bondAngle x = angle mH mO Aeq Beq := (solution hm hM ha hb).mp
    ⟨by rw [bondAngle_eq hw]; exact hw.2.2.1,_,mul_pos hu hw.1,hA,hB⟩
  have hr := ratio_range hm hM ha hb
  have hc : cos (radians (bondAngle x)) = ratio mH mO Aeq Beq := by
    rw [ht,show radians (angle mH mO Aeq Beq) = arccos (ratio mH mO Aeq Beq) by
      unfold radians angle
      field_simp]
    exact cos_arccos hr.1.le hr.2.le
  have hq := sin_sq_eq_half_sub (radians (bondAngle x)/2)
  rw [mul_div_cancel₀ _ two_ne_zero,hc] at hq
  rw [momentB,mul_pow,hq] at hB
  have hp := sub_pos.mpr hr.2
  refine ⟨ht,(eq_div_iff (by positivity)).mpr ?_⟩
  linear_combination hB

/-- The data and axis assignment determine a unique physical internal
geometry, even though the two labeled OH lengths are free inputs. -/
theorem water_geometry {u : ℝ} (hu : 0 < u) :
    ∃ x, Principal u x ∧ (∀ y, Principal u y → y = x) ∧
      x 0 = x 1 ∧ u*x 0 ∈ Ioo 0.95776 0.95777 ∧
      bondAngle x ∈ Ioo 104.4828 104.4829 := by
  obtain ⟨⟨x,hx⟩,ha⟩ := reconstructed_bond hu
  have h := (principal_iff hu).mpr hx
  obtain ⟨ht,hs⟩ := recover hu h
  have hp := mul_pos hu hx.1.1
  refine ⟨x,h,?_,hx.2.1,?_,ha x hx⟩
  · intro y hy
    obtain ⟨ht',hs'⟩ := recover hu hy
    have hw := ((principal_iff hu).mp hy).1
    have hq := mul_pos hu hw.1
    have hr : y 0 = x 0 := mul_left_cancel₀ hu.ne' (by nlinarith only [hp,hq,hs,hs'])
    have ht'' := ht'.trans ht.symm
    rw [bondAngle_eq hw,bondAngle_eq hx.1] at ht''
    ext i
    fin_cases i
    · exact hr
    · exact (lengths_eq hu hy).symm.trans (hr.trans hx.2.1)
    · exact ht''
  · norm_num [K,Beq,mH,ratio,mO,Aeq] at hs
    constructor <;> nlinarith only [hs,hp]

end ShapeAnalysis.Schrodinger.Water.Spectroscopy
