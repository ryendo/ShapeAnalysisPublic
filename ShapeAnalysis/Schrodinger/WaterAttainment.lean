import ShapeAnalysis.Schrodinger.WaterOptimization

/-! A finite positive cap B on the longer bond amounts to a lower
constraint on inverse scale. Its constrained optimum can also be
eliminated analytically. This detects escape to infinity without a
spectral gap assumption. -/
noncomputable section
open Set ShapeAnalysis.Schrodinger.Dilation
namespace ShapeAnalysis.Schrodinger.Water

def inverseScale (B : ℝ) (q : Space) (u : Wave 10) :=
  max B⁻¹ (-W q u / (2*T u))

def score (B : ℝ) (q : Space) (u : Wave 10) :=
  let c := inverseScale B q u;
  -(c^2*T u + c*W q u)

def scores (B : ℝ) (C : Set ℝ) : Set ℝ :=
  {v | ∃ q ∈ sectionShapes, q 2 ∈ C ∧ ∃ u, Trial spin u ∧ score B q u = v}

def angular (C : Set ℝ) : Set Space := {x | x 2 ∈ C}

variable {B b r : ℝ} {C : Set ℝ} {q : Space} {u : Wave 10}

theorem inverseScale_pos (hb : 0 < B) (q : Space) (u : Wave 10) :
    0 < inverseScale B q u := lt_of_lt_of_le (inv_pos.mpr hb) (le_max_left _ _)

theorem score_best (q : Space) (hu : Trial spin u) {c : ℝ} (hc : B⁻¹ ≤ c) :
    -score B q u ≤ c^2*T u + c*W q u := by
  have ht := T_pos hu
  unfold score inverseScale
  dsimp only
  rw [neg_neg]
  rcases le_total B⁻¹ (-W q u / (2*T u)) with h|h
  · rw [max_eq_right h]
    apply le_of_mul_le_mul_left _ (show 0 < 4*T u by positivity)
    field_simp
    nlinarith only [sq_nonneg (2*c*T u+W q u)]
  · rw [max_eq_left h]
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ B⁻¹*(2*T u) + W q u by linarith),mul_nonneg ht.le (sq_nonneg (c-B⁻¹))]

theorem scores_bound_iff (hb : 0 < B) :
    b ∈ upperBounds (scores B C) ↔
      ∀ x ∈ boundedShapes B ∩ angular C, -b ≤ value x := by
  constructor
  · rintro h x ⟨hx,ha⟩
    obtain ⟨q,hq,r,hr,he,ht,hrm⟩ := normalize_shape hx.1
    have hB : r ≤ B := hrm.trans_le (max_le hx.2.1 hx.2.2)
    have hc : q 2 ∈ C := by rw [ht,bondAngle_eq hx.1]; exact ha
    rw [← he]
    apply (value_spec (scale_valid hr hq.1)).2.2.2
    rintro _ ⟨v,hv,rfl⟩
    have hu := trial hr hv
    have hl := h (show score B q (state r v) ∈ scores B C from ⟨q,hq,hc,_,hu,rfl⟩)
    have hu' := score_best q hu (inv_anti₀ hr hB)
    rw [← dilated hr q hu,show state r⁻¹ (state r v) = v by
      simpa only [inv_inv] using undo (inv_ne_zero hr.ne') v] at hu'
    exact (neg_le_neg hl).trans hu'
  · rintro h _ ⟨q,hq,hc,v,hv,rfl⟩
    let c := inverseScale B q v
    have hp : 0 < c := inverseScale_pos hb q v
    have hc' : c⁻¹ ≤ B := by
      simpa using inv_anti₀ (inv_pos.mpr hb) (show B⁻¹ ≤ c from le_max_left _ _)
    have hr := inv_pos.mpr hp
    have hx := scale_valid hr hq.1
    have he : scale c⁻¹ q ∈ boundedShapes B ∩ angular C := by
      refine ⟨⟨hx,?_,?_⟩,hc⟩
      · exact (mul_le_of_le_one_right hr.le hq.2.1).trans hc'
      · change c⁻¹ * q 1 ≤ B
        rwa [hq.2.2,mul_one]
    have hi := BO.upper _ (value_spec hx) (trial (inv_pos.mpr hr) hv)
    rw [dilated hr q hv,inv_inv] at hi
    exact neg_le.mp ((h _ he).trans hi)

theorem all_scores_le (hb : 0 < B) (C : Set ℝ) :
    -optimum ∈ upperBounds (scores B C) := by
  rw [scores_bound_iff hb,neg_neg]
  exact fun _ h => optimum_le h.1.1

/-- Exact comparison of the unconstrained level with the kinetic and
Coulomb forms on the normalized section. -/
theorem global_bound_iff {b : ℝ} :
    -optimum ≤ b ↔ ∀ q ∈ sectionShapes, ∀ u, Trial spin u → gain q u ≤ b := by
  constructor
  · exact fun h _ hq _ hu => (gain_bound hq.1 hu).trans h
  · intro h
    apply shape_optimization.2
    rintro _ ⟨q,hq,rfl⟩
    apply (strength_spec hq.1).1.2
    rintro _ ⟨v,hv,rfl⟩
    exact h q hq v hv

/-- Some finite length cap already gives the unrestricted supremum
on the specified angle set. Only wave function comparisons occur. -/
def reaches (C : Set ℝ) : Prop :=
  ∃ B > 0, ∀ b ∈ upperBounds (scores B C),
    ∀ q ∈ sectionShapes, ∀ u, Trial spin u → gain q u ≤ b

theorem reaches_iff (hC : IsClosed C) :
    reaches C ↔ ∃ x ∈ shapes, IsMinOn value shapes x ∧ bondAngle x ∈ C := by
  constructor
  · rintro ⟨B,hB,h⟩
    have hn : (boundedShapes B ∩ angular C).Nonempty := by
      by_contra hne
      have hb : -optimum - 1 ∈ upperBounds (scores B C) :=
        (scores_bound_iff hB).mpr (fun x hx => (hne ⟨x,hx⟩).elim)
      have := global_bound_iff.mpr (h _ hb)
      linarith
    have hc : IsClosed (angular C) := hC.preimage
      (show Continuous (fun x : Space => x 2) from PiLp.continuous_apply _ _ _)
    obtain ⟨x,hx,hm⟩ := bounded_minimum_on hc hn
    have h' : -value x ∈ upperBounds (scores B C) := by
      rw [scores_bound_iff hB,neg_neg]
      exact fun _ hy => hm hy
    have hi := global_bound_iff.mpr (h _ h')
    refine ⟨x,hx.1.1,(optimal_iff hx.1.1).mpr (le_antisymm (by linarith)
      (optimum_le hx.1.1)),?_⟩
    rw [bondAngle_eq hx.1.1]
    exact hx.2
  · rintro ⟨x,hx,hm,ha⟩
    let B := max (x 0) (x 1)
    have hp : 0 < B := hx.1.trans_le (le_max_left _ _)
    rw [bondAngle_eq hx] at ha
    have he : x ∈ boundedShapes B ∩ angular C :=
      ⟨⟨hx,le_max_left _ _,le_max_right _ _⟩,ha⟩
    refine ⟨B,hp,?_⟩
    intro b hb
    have hl := (scores_bound_iff hp).mp hb x he
    exact global_bound_iff.mp (by linarith [(optimal_iff hx).mp hm])

/-- At each finite cap, one trial beats a uniform bound on all competing
electronic states and shapes in C. The margin may shrink with the cap. -/
theorem not_reaches_iff :
    ¬ reaches C ↔ ∀ B > 0, ∃ b ∈ upperBounds (scores B C),
      ∃ q ∈ sectionShapes, ∃ u, Trial spin u ∧ b < gain q u := by
  unfold reaches
  push Not
  rfl

/-- Exact decision problem for the water angle. There is no a priori
bond-length cutoff, eigenvalue gap or assertion of a unique minimum.
The right side uses only T and W on the section of normalized shapes. -/
theorem angle_optimization_iff :
    ((∃ x ∈ shapes, surface x (value x) ∧ IsMinOn value shapes x) ∧
      ∀ x ∈ shapes, IsMinOn value shapes x → bondAngle x ∈ Ioo 104 105) ↔
    reaches univ ∧ ∀ B > 0, ∃ b ∈ upperBounds (scores B (Ioo 104 105)ᶜ),
      ∃ q ∈ sectionShapes, ∃ u, Trial spin u ∧ b < gain q u := by
  rw [← not_reaches_iff,reaches_iff isClosed_univ,reaches_iff isOpen_Ioo.isClosed_compl]
  constructor
  · rintro ⟨⟨x,hx,_,hm⟩,ha⟩
    refine ⟨⟨x,hx,hm,mem_univ _⟩,?_⟩
    rintro ⟨y,hy,hm',hc⟩
    exact hc (ha y hy hm')
  · rintro ⟨⟨x,hx,hm,_⟩,ha⟩
    refine ⟨⟨x,hx,value_spec hx,hm⟩,?_⟩
    intro y hy hm'
    by_contra hc
    exact ha ⟨y,hy,hm',hc⟩

end ShapeAnalysis.Schrodinger.Water
