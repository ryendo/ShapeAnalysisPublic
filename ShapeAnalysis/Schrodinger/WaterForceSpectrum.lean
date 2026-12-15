import ShapeAnalysis.Schrodinger.WaterForceBudget
import ShapeAnalysis.Schrodinger.WaterSpectralOptimization

/-! Sufficient force and spectral tests at a cap of two bohr. The
conclusion includes achievement by an eigenvalue, as well as exclusion
of every competing spectral point at the same height. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ∀ x : shapes, Realization x.val E)

/-- Single-state data at an individual geometry outside the sector. -/
def ResolvesForce (x : shapes) (b σ : ℝ) : Prop :=
  ∃ v : State, ‖(P x).embed v‖ < 10 ∧
    (∃ n, Nonempty ((P x).Complement ((P x).embed v) (energy (system x.val) v.val) (1/1000) n)) ∧
    ‖(P x).residual ((P x).embed v) (energy (system x.val) v.val)‖ ≤ 1/10^11 ∧
    1/10000 < σ*(response x.val v.val-b)

/-- Inside the sector only a positive complement bound is used. -/
def IsolatesGround (x : shapes) : Prop :=
  ∃ (v : State) (κ : ℝ), 0 < κ ∧
    ∃ n, Nonempty ((P x).Complement ((P x).embed v) (energy (system x.val) v.val) κ n)

variable {P}

theorem ResolvesForce.side (common : ∀ x y, (P x).embed = (P y).embed)
    {x : shapes} (hk : (P x).KineticBound 8) (hr : x.val 1 ≤ 2)
    {b σ : ℝ} (hb : b ∈ Icc 0 1) (hs : |σ| ≤ 1)
    (h : ResolvesForce P x b σ) : ForceSide x.val b σ := by
  obtain ⟨v,hv,⟨n,⟨C⟩⟩,he,hg⟩ := h
  apply Realization.short_bond_test x.property hr hk _ v hv C he hs hb hg
  filter_upwards [stretch_near x.property] with r hy
  exact (P x).carries_of_common (P ⟨_,hy⟩) (common _ _)

variable [CompleteSpace E]
    (h : ∀ x, ∃ s : ℝ, IsCoercive ((P x).a + s • (P x).m))

theorem IsolatesGround.eigen {x : shapes} (hg : IsolatesGround P x) :
    Module.End.HasEigenvalue (operator345 P h x).toLinearMap (value x.val + 345)⁻¹ := by
  obtain ⟨v,κ,hκ,n,⟨C⟩⟩ := hg
  let η := ‖(P x).residual ((P x).embed v) (energy (system x.val) v.val)‖
  have hp := (P x).pin ((P x).unit v) ((P x).energy_eq v) hκ C
    (le_refl η) (le_of_eq (div_mul_cancel₀ (η^2) hκ.ne').symm)
  unfold operator345
  exact ((P x).eigenvalue x.property _ v.property hp).2.1

set_option maxHeartbeats 500000 in
/-- A conditional spectral exclusion test. All computational and
analytic premises are explicit. Neither trial attainment nor equality
of the OH lengths is required. -/
theorem spectral_angle_from_force {c : Space} (hc : c ∈ boundedShapes 2)
    (common : ∀ x y, (P x).embed = (P y).embed)
    (hk : ∀ x, (P x).KineticBound 8)
    (tail : TailTest 2 c)
    (data : ∀ x : shapes, x.val ∈ boundedShapes 2 → candidate x.val → value x.val ≤ value c →
      (x.val 0 ≤ x.val 1 → bondAngle x.val ≤ 104 → ResolvesForce P x 0.31725 (-1)) ∧
      (x.val 1 ≤ x.val 0 → 105 ≤ bondAngle x.val → ResolvesForce P x 0.31512 1) ∧
      (bondAngle x.val ∈ Ioo 104 105 → IsolatesGround P x)) :
    (∃ x : shapes, Module.End.HasEigenvalue (operator345 P h x).toLinearMap (optimum+345)⁻¹) ∧
    (∀ x : shapes, ∀ t ∈ spectrum ℝ (operator345 P h x), t ≤ (optimum+345)⁻¹) ∧
    ∀ x : shapes, (optimum+345)⁻¹ ∈ spectrum ℝ (operator345 P h x) →
      IsMinOn value shapes x.val ∧ bondAngle x.val ∈ Ioo 104 105 ∧
      Module.End.HasEigenvalue (operator345 P h x).toLinearMap (optimum+345)⁻¹ := by
  have hs : SectorTest 2 c := by
    intro x hx ha hv
    obtain ⟨hl,hr,_⟩ := data ⟨x,hx.1⟩ hx ha hv
    exact ⟨fun o a => (hl o a).side (P := P) (x := ⟨x,hx.1⟩)
        common (hk ⟨x,hx.1⟩) hx.2.2 (by norm_num [mem_Icc]) (by norm_num),
      fun o a => (hr o a).side (P := P) (x := ⟨x,hx.1⟩)
        common (hk ⟨x,hx.1⟩) hx.2.2 (by norm_num [mem_Icc]) (by norm_num)⟩
  obtain ⟨⟨z,hz,_,hm⟩,ha⟩ := angle_from_force hc tail hs
  have he (x : shapes) (hn : IsMinOn value shapes x.val) :
      Module.End.HasEigenvalue (operator345 P h x).toLinearMap (optimum+345)⁻¹ := by
    have hx := (tail.minimum hc).2 _ x.property hn
    have hg := (data x hx (candidate_of_minimum x.property hn) (hn hc.1)).2.2 (ha _ x.property hn)
    rw [← (optimal_iff x.property).mp hn]
    exact hg.eigen h
  refine ⟨⟨⟨z,hz⟩,he ⟨z,hz⟩ hm⟩,fun x t ht => (spectral_supremum P h).1 ⟨x,ht⟩,?_⟩
  intro x ht
  have hn := (spectral_maximizer P h x).mp ht
  exact ⟨hn,ha _ x.property hn,he x hn⟩

end ShapeAnalysis.Schrodinger.Water
