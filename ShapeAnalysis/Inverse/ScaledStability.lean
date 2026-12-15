import ShapeAnalysis.Inverse.FirstThree
import ShapeAnalysis.Inverse.RatioEstimate

/-! Stability of the positive dilation and shape for perturbed triples. -/
noncomputable section
open Set
namespace ShapeAnalysis.Triangle
variable {T : Triangle} {r m C L U R δ s P Z K : ℝ}

abbrev Parameters := Plane × Set.Ioi (0 : ℝ)

private theorem scale_equation (T : Triangle) (p : Parameters) :
    p.2.val^2 * (T.scaledVary p).firstThree.1 = (T.vary p.1).eigenvalue 1 := by
  have h : 0 < p.2.val := p.2.property
  change p.2.val^2 * ((T.vary p.1).scale p.2.val h).eigenvalue 1 = _
  rw [eigenvalue_scale,mul_div_cancel₀ _ (by positivity)]

private theorem first_bound (h : LevelEstimate T 1 r C) (hu : T.eigenvalue 1 ≤ U)
    {x y : Plane} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |(T.vary x).eigenvalue 1 - (T.vary y).eigenvalue 1| ≤
      U*(2+5*C*r)*dist x y := by
  have hp := T.eigenvalue_pos 1
  have hr := h.control.radius
  have hc := h.control.nonneg
  have he : |T.relativeLevel 1 x - T.relativeLevel 1 y| ≤ (2+5*C*r)*‖x-y‖ := by
    have hb := h.control.secant hx hy
    have ha := h.rate (x-y)
    rw [show T.relativeLevel 1 x - T.relativeLevel 1 y =
      (T.relativeLevel 1 x - T.relativeLevel 1 y - T.levelRate 1 (x-y)) + T.levelRate 1 (x-y) by ring]
    apply (abs_add_le _ _).trans
    linarith only [hb,ha]
  rw [relativeLevel,relativeLevel,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (T.eigenvalue 1)] at he
  rw [dist_eq_norm,mul_assoc U]
  exact he.trans (mul_le_mul_of_nonneg_right hu (by positivity))

private theorem scale_bounds (h : LevelEstimate T 1 r C)
    (hl : L ≤ T.eigenvalue 1) (hu : T.eigenvalue 1 ≤ U)
    (hd : 0 < L-δ) (ha : 2*r+C*r^2 ≤ 3*r) (hr : 3*r ≤ 1)
    (hP : 0 ≤ P)
    (hlo : s^2*(U+δ) ≤ L*(1-3*r)) (hhi : U*(1+3*r) ≤ P*(L-δ))
    {p : Parameters} (hx : ‖p.1‖ ≤ r) (hw : dist (T.scaledVary p).firstThree T.firstThree ≤ δ) :
    s ≤ p.2.val ∧ p.2.val^2 ≤ P := by
  have hp := T.eigenvalue_pos 1
  have hy := abs_le.mp ((h.near hx).trans ha)
  unfold relativeLevel at hy
  have hl' : L*(1-3*r) ≤ (T.vary p.1).eigenvalue 1 := by
    apply (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hr)).trans
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (by linarith [hy.1])
  have hu' : (T.vary p.1).eigenvalue 1 ≤ U*(1+3*r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by linarith [h.control.radius]))
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (by linarith [hy.2])
  let a := (T.scaledVary p).firstThree.1
  have hb : |a-T.eigenvalue 1| ≤ δ := by
    rw [Prod.dist_eq] at hw
    exact Real.dist_eq _ _ ▸ (max_le_iff.mp hw).1
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have h₁ : L-δ ≤ a := by linarith
  have h₂ : a ≤ U+δ := by linarith
  rw [← scale_equation T p] at hl' hu'
  have hpos : 0 < p.2.val := p.2.property
  constructor
  · apply le_of_sq_le_sq _ hpos.le
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)).trans
      (hlo.trans hl')) (hd.trans_le h₁)
  · exact le_of_mul_le_mul_right (hu'.trans (hhi.trans
      (mul_le_mul_of_nonneg_left h₁ hP))) (hd.trans_le h₁)

private theorem divide_error {u v : ℝ × ℝ × ℝ} {A E : ℝ}
    (hl : 0 < A) (hu : A ≤ u.1) (hv : 0 < v.1)
    (hb : |(normalizeData v).1| ≤ R) (hc : |(normalizeData v).2| ≤ R)
    (he : 0 ≤ E) (ht : 1+R ≤ E*A) :
    dist (normalizeData u) (normalizeData v) ≤ E*dist u v := by
  have hd : (1+R)*dist u v ≤ E*dist u v*A := by
    rw [mul_right_comm E]
    exact mul_le_mul_of_nonneg_right ht dist_nonneg
  have h : dist u.1 v.1 ≤ dist u v ∧ dist u.2.1 v.2.1 ≤ dist u v ∧
      dist u.2.2 v.2.2 ≤ dist u v := by
    have h' : dist u v ≤ dist u v := le_rfl
    nth_rw 1 [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at h'
    exact h'
  rw [Prod.dist_eq]
  exact max_le (data_error hl hu hv hb h.2.1 h.1 (mul_nonneg he dist_nonneg) hd)
    (data_error hl hu hv hc h.2.2 h.1 (mul_nonneg he dist_nonneg) hd)

private theorem shape_dist (h : RecoveryOn T.ratioMap r m)
    (hl : L ≤ T.eigenvalue 1) (hu : T.ratios.1 ≤ R) (hv : T.ratios.2 ≤ R)
    (hd : 0 < L-δ) (hδ : (1+R)*δ ≤ m*r*(L-δ))
    (hz : 0 ≤ Z) (hZ : 1+(R+m*r) ≤ m*Z*(L-δ))
    {p q : Parameters} (hx : ‖p.1‖ ≤ r) (hy : ‖q.1‖ ≤ r)
    (hw : dist (T.scaledVary p).firstThree T.firstThree ≤ δ)
    (hv' : dist (T.scaledVary q).firstThree T.firstThree ≤ δ) :
    dist p.1 q.1 ≤ Z * dist (T.scaledVary p).firstThree (T.scaledVary q).firstThree := by
  have hm := h.margin
  have ha := (mul_pos hm h.radius).le
  have hp := (normalized_near hl hu hv hd ha hδ hw).1
  obtain ⟨hq,hq'⟩ := normalized_near hl hu hv hd ha hδ hv'
  rw [Prod.dist_eq,max_le_iff] at hq'
  have aux {a b : ℝ} (e : dist a b ≤ m*r) (hb : b ≤ R) (hp' : 0 < b) :
      |a| ≤ R+m*r := by
    rw [Real.dist_eq] at e
    rw [show a = b + (a-b) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_pos hp']) e)
  have he := divide_error hd hp (hd.trans_le hq)
    (aux hq'.1 hu (div_pos (T.eigenvalue_pos 2) (T.eigenvalue_pos 1)))
    (aux hq'.2 hv (div_pos (T.eigenvalue_pos 3) (T.eigenvalue_pos 1)))
    (mul_nonneg hm.le hz) hZ
  rw [show normalizeData (T.scaledVary p).firstThree = T.ratioMap p.1 from
    data_scale _ _,show normalizeData (T.scaledVary q).firstThree = T.ratioMap q.1 from
    data_scale _ _] at he
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc]
  exact (h.lower p.1 (by simpa using hx) q.1 (by simpa using hy)).trans he

/-- Both parameters, including the dilation, are stable for any two fits
whose observations are in the specified closed ball of triples. -/
theorem stable_three (h : RecoveryOn T.ratioMap r m) (hc : LevelEstimate T 1 r C)
    (hl : L ≤ T.eigenvalue 1) (hu : T.eigenvalue 1 ≤ U)
    (h₂ : T.ratios.1 ≤ R) (h₃ : T.ratios.2 ≤ R)
    (hd : 0 < L-δ) (hδ : (1+R)*δ ≤ m*r*(L-δ))
    (ha : 2*r+C*r^2 ≤ 3*r) (hr : 3*r ≤ 1) (hs : 0 < s) (hP : 0 ≤ P)
    (hlo : s^2*(U+δ) ≤ L*(1-3*r)) (hhi : U*(1+3*r) ≤ P*(L-δ))
    (hz : 0 ≤ Z) (hZ : 1+(R+m*r) ≤ m*Z*(L-δ)) (hK : Z ≤ K)
    (hk : U*(2+5*C*r)*Z+P ≤ 2*s*(L-δ)*K)
    {p q : Parameters} (hx : ‖p.1‖ ≤ r) (hy : ‖q.1‖ ≤ r)
    (hw : dist (T.scaledVary p).firstThree T.firstThree ≤ δ)
    (hv : dist (T.scaledVary q).firstThree T.firstThree ≤ δ) :
    dist p q ≤ K * dist (T.scaledVary p).firstThree (T.scaledVary q).firstThree := by
  have hd' := shape_dist h hl h₂ h₃ hd hδ hz hZ hx hy hw hv
  let u := (T.scaledVary p).firstThree
  let v := (T.scaledVary q).firstThree
  obtain ⟨hp,_⟩ := scale_bounds hc hl hu hd ha hr hP hlo hhi hx hw
  obtain ⟨hq,hq'⟩ := scale_bounds hc hl hu hd ha hr hP hlo hhi hy hv
  have hu' : L-δ ≤ u.1 :=
    (normalized_near hl h₂ h₃ hd (mul_pos h.margin h.radius).le hδ hw).1
  have hd₁ : |u.1-v.1| ≤ dist u v := by
    rw [← Real.dist_eq,Prod.dist_eq]
    exact le_max_left _ _
  have hl' := (T.eigenvalue_pos 1).trans_le hu
  have hc' := hc.control.nonneg
  have hr' := h.radius
  have hb := (first_bound hc hu hx hy).trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  rw [← scale_equation T p,← scale_equation T q] at hb
  rw [Prod.dist_eq]
  refine max_le (hd'.trans (mul_le_mul_of_nonneg_right hK dist_nonneg)) ?_
  change dist p.2.val q.2.val ≤ K * dist u v
  have he : |(p.2.val^2-q.2.val^2)*u.1| ≤ (U*(2+5*C*r)*Z+P) * dist u v := by
    rw [show (p.2.val^2-q.2.val^2)*u.1 =
      (p.2.val^2*u.1-q.2.val^2*v.1) - q.2.val^2*(u.1-v.1) by ring,add_mul,mul_assoc _ Z]
    apply (abs_sub _ _).trans
    apply add_le_add hb
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hq' hd₁ (abs_nonneg _) hP
  rw [sq_sub_sq,abs_mul,abs_mul,abs_of_pos (hd.trans_le hu'),
    abs_of_pos (by linarith : 0 < p.2.val+q.2.val)] at he
  rw [Real.dist_eq]
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < 2*s) hd)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk dist_nonneg)
  refine le_trans ?_ he
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hu'
    hd.le (mul_nonneg (by linarith) (abs_nonneg _))

end ShapeAnalysis.Triangle
