import ShapeAnalysis.Schrodinger.WaterForceRegion
import ShapeAnalysis.Schrodinger.WaterAngleExclusion
import ShapeAnalysis.Schrodinger.WaterSymmetry

/-! Force tests for escape to infinity and for the two angular sectors.
All estimates can be restricted to a single energy sublevel. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

variable {x c : Space} {B D b σ : ℝ}

/-- A signed margin for states of small energy excess. The energy is
measured at the original geometry, the field at a nearby radius. -/
def ForceSide (x : Space) (b σ : ℝ) : Prop :=
  ∃ ε > 0, ∃ γ > 0, ∀ᶠ r in 𝓝 (x 1), ∀ u, Trial spin u →
    energy (system x) u < value x + ε → γ ≤ σ*(response (stretchOH x r) u - b)

theorem ForceSide.at_minimum (h : ForceSide x b σ) (hx : x ∈ shapes)
    (hm : IsMinOn value shapes x) : 0 < σ*(push x - b) := by
  obtain ⟨ε,hε,γ,hγ,hw⟩ := h
  by_contra! hn
  have hc : Continuous (fun p : ℝ => σ*(p-b)) := by fun_prop
  have hu := hc.continuousAt (x := push x) (gt_mem_nhds (hn.trans_lt hγ))
  obtain ⟨r,hr,v,hv,_,he,_,hp⟩ := force_limit hx hm hw hu hε
  rw [← (optimal_iff hx).mp hm] at he
  exact not_lt_of_ge (hr v hv he) hp

theorem ForceSide.no_cap_minimum (h : ForceSide x (push x) 1)
    (hx : x ∈ boundedShapes D) : ¬ IsMinOn value (boundedShapes D) x := by
  intro hm
  obtain ⟨ε,hε,γ,hγ,hw⟩ := h
  obtain ⟨r,hr,_,v,hv,_,he,_,hp⟩ := capped_force hx hm hw hε hγ
  linarith only [hp,hr v hv he]

theorem exchange_bounded (hx : x ∈ boundedShapes B) : exchange x ∈ boundedShapes B :=
  ⟨exchange_valid hx.1,hx.2.2,hx.2.1⟩

theorem exchange_minimum {S : Set Space} (hx : x ∈ shapes) (hm : IsMinOn value S x) :
    IsMinOn value S (exchange x) := by
  intro y hy
  change value (exchange x) ≤ value y
  rw [exchange_value hx]
  exact hm hy

/-- At every finite cap the longer bond can be chosen as the second.
Exchange need not preserve a particular trial state. -/
theorem ordered_cap (hD : 0 < D) :
    ∃ x ∈ boundedShapes D, x 0 ≤ x 1 ∧ IsMinOn value (boundedShapes D) x := by
  obtain ⟨x,hx,_,hm⟩ := bounded_minimum hD
  rcases le_total (x 0) (x 1) with h|h
  · exact ⟨x,hx,h,hm⟩
  exact ⟨exchange x,exchange_bounded hx,h,exchange_minimum hx.1 hm⟩

/-- No positive gap at infinity is required. It suffices to exclude
outward forces of the wrong sign at low energy on the longer bond. -/
def TailTest (B : ℝ) (c : Space) : Prop :=
  ∀ x ∈ shapes, value x ≤ value c → x 0 ≤ x 1 → B < x 1 → ForceSide x (push x) 1

theorem TailTest.trap (tail : TailTest B c) (hc : c ∈ boundedShapes D)
    (hx : x ∈ boundedShapes D) (hm : IsMinOn value (boundedShapes D) x) :
    x ∈ boundedShapes B := by
  have bound {z : Space} (hz : z ∈ boundedShapes D)
      (hmz : IsMinOn value (boundedShapes D) z) (ho : z 0 ≤ z 1) : z 1 ≤ B := by
    by_contra! hb
    exact (tail z hz.1 (hmz hc) ho hb).no_cap_minimum hz hmz
  rcases le_total (x 0) (x 1) with h|h
  · have hb := bound hx hm h
    exact ⟨hx.1,h.trans hb,hb⟩
  have hb : x 0 ≤ B := bound (exchange_bounded hx) (exchange_minimum hx.1 hm) h
  exact ⟨hx.1,hb,h.trans hb⟩

theorem TailTest.minimum (tail : TailTest B c) (hc : c ∈ boundedShapes B) :
    (∃ z ∈ boundedShapes B, IsMinOn value shapes z) ∧
    ∀ x ∈ shapes, IsMinOn value shapes x → x ∈ boundedShapes B := by
  have cap (x : Space) (hx : x ∈ shapes) :
      ∃ D > 0, c ∈ boundedShapes D ∧ x ∈ boundedShapes D := by
    let D := max B (max (x 0) (x 1))
    have hb : B ≤ D := le_max_left _ _
    have h : max (x 0) (x 1) ≤ D := le_max_right _ _
    exact ⟨D,hx.1.trans_le ((le_max_left _ _).trans h),
      ⟨hc.1,hc.2.1.trans hb,hc.2.2.trans hb⟩,hx,(le_max_left _ _).trans h,
      (le_max_right _ _).trans h⟩
  constructor
  · obtain ⟨z,hz,_,hm⟩ := bounded_minimum (hc.1.1.trans_le hc.2.1)
    refine ⟨z,hz,?_⟩
    intro x hx
    obtain ⟨D,hD,hc',hx'⟩ := cap x hx
    obtain ⟨w,hw,_,hn⟩ := bounded_minimum hD
    exact le_trans (show value z ≤ value w from hm (tail.trap hc' hw hn)) (hn hx')
  intro x hx hm
  obtain ⟨D,_,hc',hx'⟩ := cap x hx
  exact tail.trap hc' hx' (fun _ hy => hm hy.1)

/-- An escaping sequence of low energy cap minimizers is necessary in
the absence of attainment. This statement has no electronic hypotheses. -/
theorem escape_force (none : ¬ ∃ x ∈ shapes, IsMinOn value shapes x)
    (hc : c ∈ boundedShapes B) {δ ε γ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ x ∈ shapes, B < x 1 ∧ x 0 ≤ x 1 ∧ value x ≤ value c ∧
      ∃ r, |r-x 1| < δ ∧ r ≤ x 1 ∧ ∃ v, Trial spin v ∧ stretchOH x r ∈ shapes ∧
        energy (system x) v < value x + ε ∧
        energy (system (stretchOH x r)) v ≤ energy (system x) v ∧
        response (stretchOH x r) v < push x + γ := by
  obtain ⟨z,hz,_,hm⟩ := bounded_minimum (hc.1.1.trans_le hc.2.1)
  have hn : ¬ ∀ y ∈ shapes, value z ≤ value y := fun h => none ⟨z,hz.1,fun _ hy => h _ hy⟩
  push Not at hn
  obtain ⟨y,hy,hlt⟩ := hn
  have hd : B ≤ max B (max (y 0) (y 1)) := le_max_left _ _
  have hd' : max (y 0) (y 1) ≤ max B (max (y 0) (y 1)) := le_max_right _ _
  obtain ⟨x,hx,ho,h⟩ := ordered_cap (hc.1.1.trans_le (hc.2.1.trans hd))
  have he : value x ≤ value y := h ⟨hy,(le_max_left _ _).trans hd',(le_max_right _ _).trans hd'⟩
  have hb : B < x 1 := by
    by_contra! hb
    exact not_lt_of_ge (show value z ≤ value x from hm ⟨hx.1,ho.trans hb,hb⟩) (he.trans_lt hlt)
  obtain ⟨r,hr,hr',v,hv,hs,he',hk,hf⟩ := capped_force hx h (Metric.ball_mem_nhds _ hδ) hε hγ
  exact ⟨x,hx.1,hb,ho,(he.trans hlt.le).trans (hm hc),r,
    by simpa [Metric.mem_ball,Real.dist_eq] using hr,hr',v,hv,hs.1,he',hk,hf⟩

theorem exchange_angle (hx : x ∈ shapes) : bondAngle (exchange x) = bondAngle x := by
  rw [bondAngle_eq (exchange_valid hx),bondAngle_eq hx]
  rfl

/-- A minimizer outside the requested interval would require electronic
responses beyond the corresponding threshold at arbitrarily small energy
excess, with the angle held exactly fixed. -/
theorem forbidden_response (hx : x ∈ shapes) (hm : IsMinOn value shapes x)
    (ha : bondAngle x ∉ Ioo 104 105) :
    ∃ y ∈ shapes, bondAngle y = bondAngle x ∧ IsMinOn value shapes y ∧
      ∀ δ > 0, ∀ ε > 0, ∃ r, |r-y 1| < δ ∧ ∃ v, Trial spin v ∧
        stretchOH y r ∈ shapes ∧ energy (system y) v < optimum + ε ∧
        energy (system (stretchOH y r)) v ≤ energy (system y) v ∧
        ((bondAngle y ≤ 104 ∧ y 0 ≤ y 1 ∧ 0.31725 < response (stretchOH y r) v) ∨
         (105 ≤ bondAngle y ∧ y 1 ≤ y 0 ∧ response (stretchOH y r) v < 0.31512)) := by
  have aux (y : Space) (hy : y ∈ shapes)
      (h : (bondAngle y ≤ 104 ∧ y 0 ≤ y 1) ∨ (105 ≤ bondAngle y ∧ y 1 ≤ y 0)) :
      ∃ U ∈ 𝓝 (push y), ∀ t ∈ U,
        (bondAngle y ≤ 104 ∧ y 0 ≤ y 1 ∧ 0.31725 < t) ∨
        (105 ≤ bondAngle y ∧ y 1 ≤ y 0 ∧ t < 0.31512) := by
    rcases h with ⟨a,o⟩|⟨a,o⟩
    · exact ⟨Ioi _,lt_mem_nhds (push_long hy o a),fun _ ht => .inl ⟨a,o,ht⟩⟩
    exact ⟨Iio _,gt_mem_nhds (push_short hy o a),fun _ ht => .inr ⟨a,o,ht⟩⟩
  have sel : ∃ y ∈ shapes, bondAngle y = bondAngle x ∧ IsMinOn value shapes y ∧
      ((bondAngle y ≤ 104 ∧ y 0 ≤ y 1) ∨ (105 ≤ bondAngle y ∧ y 1 ≤ y 0)) := by
    rcases le_total (x 0) (x 1) with h|h <;> by_cases a : bondAngle x ≤ 104
    · exact ⟨x,hx,rfl,hm,.inl ⟨a,h⟩⟩
    · exact ⟨exchange x,exchange_valid hx,exchange_angle hx,exchange_minimum hx hm,
        .inr ⟨by rw [exchange_angle hx]; exact le_of_not_gt (fun t => ha ⟨lt_of_not_ge a,t⟩),h⟩⟩
    · exact ⟨exchange x,exchange_valid hx,exchange_angle hx,exchange_minimum hx hm,
        .inl ⟨by rw [exchange_angle hx]; exact a,h⟩⟩
    exact ⟨x,hx,rfl,hm,.inr ⟨le_of_not_gt (fun t => ha ⟨lt_of_not_ge a,t⟩),h⟩⟩
  obtain ⟨y,hy,hb,hn,h⟩ := sel
  obtain ⟨U,hu,ht⟩ := aux y hy h
  refine ⟨y,hy,hb,hn,?_⟩
  intro δ hδ ε hε
  obtain ⟨r,hr,v,hv,hs,he,hv',hp⟩ := force_limit hy hn (Metric.ball_mem_nhds _ hδ) hu hε
  exact ⟨r,by simpa [Metric.mem_ball,Real.dist_eq] using hr,v,hv,hs,he,hv',ht _ hp⟩

/-- Pure geometry after eliminating the unknown optimal energy. -/
def forceRegion (x : Space) : Prop :=
  (90 ≤ bondAngle x → 0.068 < x 1) ∧
  ∀ a ∈ Icc (1/2 : ℝ) 1, (2*a-1)*|push x+8| ≤
    8*(x 1)^2*(a^2*(44065/128) - a*(system x).repulsion)

theorem in_forceRegion (hx : x ∈ shapes) (hm : IsMinOn value shapes x) : forceRegion x := by
  refine ⟨obtuse_radius hx hm,?_⟩
  intro a ha
  have he := nuclear_envelope hx hm (by linarith [ha.1] : 0 < a) ha.2
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (x 1)),
    mul_le_mul_of_nonneg_left (radial_force hx hm) (by linarith [ha.1] : 0 ≤ 2*a-1)]

def candidate (x : Space) : Prop :=
  1/50 < hh x ∧ 8/x 0 + 8/x 1 + 1/hh x ≤ 44065/256 ∧
    forceRegion x ∧ forceRegion (exchange x)

theorem candidate_of_minimum (hx : x ∈ shapes) (hm : IsMinOn value shapes x) :
    candidate x := by
  refine ⟨?_,nuclear_cap hx hm,in_forceRegion hx hm,
    in_forceRegion (exchange_valid hx) (exchange_minimum hx hm)⟩
  by_contra! hn
  obtain ⟨z,hz,he⟩ := hh_improvement hx hn
  linarith only [he,show value x ≤ value z from hm hz]

/-- The lower angle tests the longer bond. The upper angle tests the
shorter one. No estimates inside the target interval are required. -/
def SectorTest (B : ℝ) (c : Space) : Prop :=
  ∀ x ∈ boundedShapes B, candidate x → value x ≤ value c →
    (x 0 ≤ x 1 → bondAngle x ≤ 104 → ForceSide x 0.31725 (-1)) ∧
    (x 1 ≤ x 0 → 105 ≤ bondAngle x → ForceSide x 0.31512 1)

theorem angle_from_force (hc : c ∈ boundedShapes B) (ht : TailTest B c)
    (hs : SectorTest B c) :
    (∃ x ∈ shapes, surface x (value x) ∧ IsMinOn value shapes x) ∧
    ∀ x ∈ shapes, IsMinOn value shapes x → bondAngle x ∈ Ioo 104 105 := by
  obtain ⟨⟨z,hz,hm⟩,hb⟩ := ht.minimum hc
  refine ⟨⟨z,hz.1,value_spec hz.1,hm⟩,?_⟩
  have left {y : Space} (hy : y ∈ shapes) (hn : IsMinOn value shapes y) (ho : y 0 ≤ y 1) :
      104 < bondAngle y := by
    by_contra! ha
    have h := ((hs y (hb y hy hn) (candidate_of_minimum hy hn) (hn hc.1)).1 ho ha).at_minimum hy hn
    linarith only [h,push_long hy ho ha]
  have right {y : Space} (hy : y ∈ shapes) (hn : IsMinOn value shapes y) (ho : y 1 ≤ y 0) :
      bondAngle y < 105 := by
    by_contra! ha
    have h := ((hs y (hb y hy hn) (candidate_of_minimum hy hn) (hn hc.1)).2 ho ha).at_minimum hy hn
    linarith only [h,push_short hy ho ha]
  intro y hy hn
  have hy' := exchange_valid hy
  have hn' := exchange_minimum hy hn
  rcases le_total (y 0) (y 1) with ho|ho
  · exact ⟨left hy hn ho,by rw [← exchange_angle hy]; exact right hy' hn' ho⟩
  exact ⟨by rw [← exchange_angle hy]; exact left hy' hn' ho,right hy hn ho⟩

end ShapeAnalysis.Schrodinger.Water
