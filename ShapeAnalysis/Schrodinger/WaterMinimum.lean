import ShapeAnalysis.Schrodinger.Water
import ShapeAnalysis.Schrodinger.Displacement

/-! A continuous ten-electron surface and attainment under a finite
upper bound on the two bond lengths. No cutoff on the angle or on
interparticle distances is imposed in the minimization. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

private theorem pos_continuous (i : Fin 3) : Continuous (fun x => (system x).pos i) := by
  fin_cases i
  · exact continuous_const
  all_goals
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop

theorem repulsion_continuous {x : Space} (hx : x ∈ shapes) :
    ContinuousAt (fun y => (system y).repulsion) x := by
  unfold ContinuousAt Nuclei.repulsion
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  exact tendsto_const_nhds.div
    (((pos_continuous i).sub (pos_continuous j)).norm.continuousAt)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((distinct hx).ne (Finset.mem_Ioi.mp hj).ne)))

def factor (x y : Space) := 1 + 16 * displacement (system x) (system y)
def shifted (x : Space) := value x - (system x).repulsion + 1000

theorem factor_pos (x y : Space) : 0 < factor x y := by
  have := displacement_nonneg (system x) (system y)
  unfold factor
  positivity

theorem factor_bounds {x y : Space} (hx : x ∈ shapes) (hy : y ∈ shapes) :
    shifted x / factor x y ≤ shifted y ∧ shifted y ≤ factor x y * shifted x := by
  have ht (z : Space) : (system z).total = 10 := by
    norm_num [Nuclei.total,system,Fin.sum_univ_succ]
  have hu := BO.move (system x) (system y) rfl (value_spec hx) (value_spec hy)
  have hl := BO.move (system y) (system x) rfl (value_spec hy) (value_spec hx)
  rw [ht,displacement_symm (system x) (system y) rfl] at hl
  rw [ht] at hu
  norm_num at hl hu
  exact ⟨(div_le_iff₀' (factor_pos x y)).mpr hl, hu⟩

theorem shifted_continuous : ContinuousOn shifted shapes := by
  intro x hx
  have hc : Continuous (factor x) := by
    unfold factor displacement
    exact continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.sub (pos_continuous i)).norm))
  have he : factor x x = 1 := by simp [factor,displacement]
  have ht : Tendsto (factor x) (𝓝[shapes] x) (𝓝 1) :=
    he ▸ hc.continuousWithinAt (x := x) (s := shapes)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun y => shifted x / factor x y) (h := fun y => factor x y * shifted x)
  · simpa using! (tendsto_const_nhds (x := shifted x)).div ht one_ne_zero
  · simpa using ht.mul (tendsto_const_nhds (x := shifted x))
  · filter_upwards [self_mem_nhdsWithin] with y hy using (factor_bounds hx hy).1
  · filter_upwards [self_mem_nhdsWithin] with y hy using (factor_bounds hx hy).2

theorem continuous : ContinuousOn value shapes := by
  have he : value = fun x => shifted x + (system x).repulsion - 1000 := by
    funext x
    unfold shifted
    ring
  rw [he]
  exact (shifted_continuous.add fun _ hx =>
    (repulsion_continuous hx).continuousWithinAt).sub continuousOn_const

/-- No singularity test on wave functions is needed to exclude collisions
on an energy sublevel. -/
def separated (t : ℝ) : Set Space :=
  {x | ∀ i j : Fin 3, i < j → (system x).charge i * (system x).charge j ≤
    (t+500) * ‖(system x).pos i - (system x).pos j‖}

theorem separated_closed (t : ℝ) : IsClosed (separated t) := by
  unfold separated
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_const (y := (system 0).charge i * (system 0).charge j))
      (continuous_const.mul ((pos_continuous i).sub (pos_continuous j)).norm)

theorem sublevel_separated {x : Space} (hx : x ∈ shapes) {t : ℝ}
    (ht : value x ≤ t) : x ∈ separated t := by
  intro i j hij
  exact (distance_lower (value_spec hx) hij).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

def boundedShapes (B : ℝ) := {x ∈ shapes | x 0 ≤ B ∧ x 1 ≤ B}

private def region (B : ℝ) : Set Space :=
  WithLp.toLp 2 '' (Icc (0 : Fin 3 → ℝ) ![B,B,180])

private theorem region_compact (B : ℝ) : IsCompact (region B) :=
  isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

private theorem region_iff {x : Space} {B : ℝ} :
    x ∈ region B ↔ x 0 ∈ Icc 0 B ∧ x 1 ∈ Icc 0 B ∧ x 2 ∈ Icc 0 180 := by
  have he : x ∈ region B ↔ x.ofLp ∈ Icc (0 : Fin 3 → ℝ) ![B,B,180] := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · exact fun h => ⟨_,h,rfl⟩
  rw [he]
  change ((∀ i, (0 : Fin 3 → ℝ) i ≤ x i) ∧ (∀ i, x i ≤ (![B,B,180] : Fin 3 → ℝ) i)) ↔ _
  simp [Fin.forall_fin_succ,mem_Icc]
  tauto

private theorem valid {t B : ℝ} :
    region B ∩ separated t ⊆ boundedShapes B := by
  rintro x ⟨hx,hs⟩
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hc⟩ := region_iff.mp hx
  refine ⟨⟨ha.lt_of_ne ?_,hb.lt_of_ne ?_,hc,?_⟩,ha',hb'⟩
  · intro h
    have hn := hs 0 1 (by decide)
    norm_num [system,← h, show (!₂[(0:ℝ),0,0] : Space) = 0 by
      ext i; fin_cases i <;> simp] at hn
  · intro h
    have hn := hs 0 2 (by decide)
    change (8:ℝ)*1 ≤ (t+500) * ‖(0:Space) - !₂[x 1 * Real.cos (x 2 * Real.pi / 180),
      x 1 * Real.sin (x 2 * Real.pi / 180),0]‖ at hn
    norm_num [← h, show (!₂[(0:ℝ),0,0] : Space) = 0 by
      ext i; fin_cases i <;> simp] at hn
  · intro h he
    have hn := hs 1 2 (by decide)
    change (1:ℝ)*1 ≤ (t+500) * ‖(!₂[x 0,0,0]:Space) - !₂[x 1 * Real.cos (x 2 * Real.pi / 180),
      x 1 * Real.sin (x 2 * Real.pi / 180),0]‖ at hn
    norm_num [h,he] at hn

private theorem region_of_bounded {B : ℝ} {x : Space} (h : x ∈ boundedShapes B) :
    x ∈ region B :=
  region_iff.mpr ⟨⟨h.1.1.le,h.2.1⟩,⟨h.1.2.1.le,h.2.2⟩,h.1.2.2.1⟩

/-- Attainment on any nonempty closed constraint in the bounded chart,
including angular slices and disconnected sets of competing angles. -/
theorem bounded_minimum_on {B : ℝ} {s : Set Space}
    (hc : IsClosed s) (hne : (boundedShapes B ∩ s).Nonempty) :
    ∃ z ∈ boundedShapes B ∩ s, IsMinOn value (boundedShapes B ∩ s) z := by
  obtain ⟨c,hc',hcs⟩ := hne
  have hs := @valid (value c) B
  have h0 : c ∈ (region B ∩ separated (value c)) ∩ s :=
    ⟨⟨region_of_bounded hc',sublevel_separated hc'.1 le_rfl⟩,hcs⟩
  obtain ⟨z,hz,he⟩ := (((region_compact B).inter_right
    (separated_closed (value c))).inter_right hc).exists_isMinOn ⟨c,h0⟩
      (continuous.mono fun _ h => (hs h.1).1)
  refine ⟨z,⟨hs hz.1,hz.2⟩,?_⟩
  intro y hy
  by_cases h : value y ≤ value c
  · exact he ⟨⟨region_of_bounded hy.1,sublevel_separated hy.1.1 h⟩,hy.2⟩
  exact (he h0).trans (le_of_not_ge h)

theorem bounded_minimum {B : ℝ} (hb : 0 < B) :
    ∃ z ∈ boundedShapes B, surface z (value z) ∧ IsMinOn value (boundedShapes B) z := by
  let c : Space := !₂[B,B,180]
  have hc : c ∈ boundedShapes B := by
    refine ⟨⟨hb,hb,?_,?_⟩,le_rfl,le_rfl⟩
    · change (180:ℝ) ∈ Icc 0 180
      norm_num
    · change (180:ℝ) = 0 → _
      norm_num
  obtain ⟨z,hz,hm⟩ := bounded_minimum_on (s := univ) isClosed_univ ⟨c,hc,mem_univ _⟩
  rw [inter_univ] at hz hm
  exact ⟨z,hz,value_spec hz.1,hm⟩

/-- A sublevel bound at a single energy suffices for global attainment. -/
theorem minimum_of_confinement {B : ℝ} {x : Space} (hx : x ∈ shapes)
    (h : ∀ y ∈ shapes, value y ≤ value x → y 0 ≤ B ∧ y 1 ≤ B) :
    ∃ z ∈ shapes, surface z (value z) ∧ IsMinOn value shapes z := by
  have hc := h x hx le_rfl
  obtain ⟨z,hz,hv,hm⟩ := bounded_minimum (hx.1.trans_le hc.1)
  refine ⟨z,hz.1,hv,?_⟩
  intro y hy
  by_cases he : value y ≤ value x
  · exact hm ⟨hy,h y hy he⟩
  exact (hm ⟨hx,hc⟩).trans (le_of_not_ge he)

end ShapeAnalysis.Schrodinger.Water
