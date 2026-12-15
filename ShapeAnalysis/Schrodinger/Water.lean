import ShapeAnalysis.Schrodinger.Trial
import ShapeAnalysis.Schrodinger.Equilibrium
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The water target in internal coordinates. The local electronic estimates
and the exterior comparisons are explicit proof obligations. -/

noncomputable section
open MeasureTheory Set Metric
namespace ShapeAnalysis.Schrodinger.Water

/-- The two OH distances in bohr and the HOH angle in degrees. -/
def shapes : Set Space := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 ∈ Icc 0 180 ∧ (x 2 = 0 → x 0 ≠ x 1)}

def system (x : Space) : Nuclei 3 where
  pos := ![0, !₂[x 0,0,0],
    !₂[x 1 * Real.cos (x 2 * Real.pi / 180), x 1 * Real.sin (x 2 * Real.pi / 180),0]]
  charge := ![8,1,1]
  nonneg := by intro j; fin_cases j <;> norm_num
  positive := by norm_num [Fin.sum_univ_succ]

def spin (i : Fin 10) : Bool := decide (i.val < 5)

def surface (x : Space) (v : ℝ) := BO (system x) spin v

theorem distinct {x : Space} (hx : x ∈ shapes) : Function.Injective (system x).pos := by
  obtain ⟨hu,hv,⟨hw,hw'⟩,hzero⟩ := hx
  let t := x 2 * Real.pi / 180
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ Real.pi := by
    unfold t
    nlinarith [mul_le_mul_of_nonneg_right hw' Real.pi_pos.le]
  let a : Space := !₂[x 0,0,0]
  let b : Space := !₂[x 1 * Real.cos t,x 1 * Real.sin t,0]
  have h01 : (0:Space) ≠ a := by
    intro e
    exact hu.ne (congrArg (fun z : Space => z 0) e)
  have h02 : (0:Space) ≠ b := by
    intro e
    have hc : 0 = x 1 * Real.cos t := congrArg (fun z : Space => z 0) e
    have hs : 0 = x 1 * Real.sin t := congrArg (fun z : Space => z 1) e
    have hc' := (mul_eq_zero.mp hc.symm).resolve_left hv.ne'
    have hs' := (mul_eq_zero.mp hs.symm).resolve_left hv.ne'
    have he := Real.sin_sq_add_cos_sq t
    norm_num [hc',hs'] at he
  have h12 : a ≠ b := by
    intro e
    rcases ht'.eq_or_lt with h | h
    · have he : x 0 = x 1 * Real.cos t := congrArg (fun z : Space => z 0) e
      rw [h,Real.cos_pi] at he
      linarith
    · rcases ht.eq_or_lt with h0|h0
      · have he : x 0 = x 1 * Real.cos t := congrArg (fun z : Space => z 0) e
        rw [← h0,Real.cos_zero,mul_one] at he
        exact hzero (by simpa [t,Real.pi_ne_zero] using h0.symm) he
      have he : 0 = x 1 * Real.sin t := congrArg (fun z : Space => z 1) e
      exact (mul_pos hv (Real.sin_pos_of_pos_of_lt_pi h0 h)).ne he
  change Function.Injective (![0,a,b] : Fin 3 → Space)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h01,h02,h12,h01.symm,h02.symm,h12.symm]

/-- Totalized outside the physical domain. All results use positive
bond lengths and angles in [0,180], excluding collisions. -/
def value (x : Space) : ℝ :=
  sInf (energy (system x) '' {u | Trial spin u})

theorem value_spec {x : Space} (hx : x ∈ shapes) : surface x (value x) := by
  obtain ⟨v,hv,_⟩ := surface_exists (system x) (distinct hx) spin
  obtain ⟨u,hu⟩ := hv.2.1
  exact ⟨hv.1,hv.2.1,isGLB_csInf ⟨_,u,hu,rfl⟩ ⟨v,hv.2.2.1⟩⟩

theorem surface_iff {x : Space} (hx : x ∈ shapes) {v : ℝ} :
    surface x v ↔ v = value x :=
  ⟨fun h => h.2.2.unique (value_spec hx).2.2,fun h => h.symm ▸ value_spec hx⟩

/-- An energy ceiling excludes nuclear collisions even for correlated states. -/
theorem repulsion_bound {x : Space} {v : ℝ} (h : surface x v) :
    (system x).repulsion ≤ v + 500 := by
  have he := BO.lower (system x) h
  have ht : (system x).total = 10 := by norm_num [Nuclei.total,system,Fin.sum_univ_succ]
  rw [ht] at he
  norm_num at he
  linarith

theorem distance_lower {x : Space} {v : ℝ} (h : surface x v)
    {i j : Fin 3} (hij : i < j) :
    (system x).charge i * (system x).charge j ≤
      (v + 500) * ‖(system x).pos i - (system x).pos j‖ := by
  let R := system x
  let f := fun a b => R.charge a * R.charge b / ‖R.pos a - R.pos b‖
  have hf a b : 0 ≤ f a b := div_nonneg (mul_nonneg (R.nonneg _) (R.nonneg _)) (norm_nonneg _)
  have hp : 0 < ‖R.pos i - R.pos j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (h.1.ne hij.ne))
  apply (div_le_iff₀ hp).mp
  have h1 : f i j ≤ ∑ k ∈ Finset.Ioi i, f i k :=
    Finset.single_le_sum (fun k _ => hf i k) (Finset.mem_Ioi.mpr hij)
  have h2 : (∑ k ∈ Finset.Ioi i, f i k) ≤ R.repulsion :=
    Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.Ioi a, f a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => hf a b)) (Finset.mem_univ i)
  exact (h1.trans h2).trans (repulsion_bound h)

/-- Neither the minimum nor its uniqueness is an input. The graph uses the
interacting ten-electron infimum on the stated real spin sector. -/
def GroundGeometry (z : Space) (v : ℝ) : Prop :=
  z ∈ shapes ∧ surface z v ∧
    ∀ y ∈ shapes, ∀ w, surface y w → v ≤ w ∧ (w = v → y = z)

/-- Local Hessian, gradient residual and external energy bounds suffice.
Each exterior bound must hold for every admissible wave function at y,
and need not have the same margin at different y. -/
theorem certify {c : Space} {r m ε : ℝ} {g : Space → Space}
    (hr : 0 ≤ r) (hs : closedBall c r ⊆ shapes)
    (hd : ∀ x ∈ closedBall c r, HasFDerivAt value (innerSL ℝ (g x)) x)
    (C : Curvature g (closedBall c r) m)
    (force : ‖g c‖ ≤ ε) (accuracy : ε / m ≤ 1/2)
    (center : c 2 = 209/2)
    (outside : ∀ y ∈ shapes, y ∉ closedBall c r →
      (system y).repulsion ≤ value c + 500 →
      ∃ b > value c, ∀ u, Trial spin u → b ≤ energy (system y) u) :
    ∃ z v, GroundGeometry z v ∧ z 2 ∈ Icc 104 105 ∧
      ∀ i, |z i - c i| ≤ ε / m := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  obtain ⟨z,hz,he,unique,loc⟩ := C.uniqueMin (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨c,hc⟩ hd
  have hdist := (loc c hc).trans (div_le_div_of_nonneg_right force C.positive.le)
  rw [dist_eq_norm] at hdist
  have hcoord (i : Fin 3) : |z i - c i| ≤ ε / m :=
    (PiLp.norm_apply_le (z-c) i).trans hdist
  refine ⟨z,value z,⟨hs hz,value_spec (hs hz),?_⟩,?_,hcoord⟩
  · intro y hy w hw
    by_cases h : y ∈ closedBall c r
    · have ew : w = value y := (surface_iff hy).mp hw
      subst w
      exact ⟨he h, fun e => unique y h e.le⟩
    by_cases hrep : (system y).repulsion ≤ value c + 500
    swap
    · have ht : value z < w := (he hc).trans_lt (by linarith [repulsion_bound hw])
      exact ⟨ht.le,fun e => False.elim (ht.ne' e)⟩
    obtain ⟨b,hb,hall⟩ := outside y hy h hrep
    have hb' : b ≤ w := by
      apply hw.2.2.2
      rintro _ ⟨u,hu,rfl⟩
      exact hall u hu
    have ht := (he hc).trans_lt (hb.trans_le hb')
    exact ⟨ht.le,fun e => False.elim (ht.ne' e)⟩
  · have ha := abs_le.mp ((hcoord 2).trans accuracy)
    constructor <;> linarith

end ShapeAnalysis.Schrodinger.Water
