import ShapeAnalysis.Variation.Accuracy

/-! Derive all isolation data and certified second differences from simplicity alone. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

theorem simple_isolated (hs : Module.finrank ℝ (eigenspace Ω k) = 1) :
    ∃ a b, IsolatedLevel Ω k a b := by
  let P := compactProblem Ω
  let r := level Ω k
  have hk : P.countLT r < k.val ∧ k.val ≤ P.countLE r :=
    (P.level_eq_iff ⟨k,valid Ω k⟩ r).mp rfl
  have hj : P.countLE r = P.countLT r + Module.finrank ℝ (eigenspace Ω k) := P.band_jump r
  rw [hs] at hj
  obtain ⟨a,b,c,h⟩ := blockGap_exists Ω k
  let j : SpectralIndex := ⟨k.val+1,Nat.succ_pos _⟩
  have hn : r < level Ω j := by
    by_contra! he
    have ht : k.val+1 ≤ P.countLE r := (P.level_le_iff ⟨j,valid _ _⟩ r).mp he
    omega
  let B := (r+level Ω j)/2
  have hl : r < B := by unfold B; linarith
  have hu : B < level Ω j := by unfold B; linarith
  have lo : k.val ≤ P.countLE B := (P.level_le_iff ⟨k,valid _ _⟩ B).mp hl.le
  have hi : ¬ k.val + 1 ≤ P.countLE B :=
    fun e => hu.not_ge ((P.level_le_iff ⟨j,valid _ _⟩ B).mpr e)
  refine ⟨a,B,h.left,hl,?_,show P.countLE B = k.val by omega⟩
  rw [h.count]
  change P.countLT r + 1 = _
  omega

namespace Motion

/-- Every simple level admits a genuine second derivative and a certified
linear-in-step error for centered differences, with no supplied branch or gap. -/
theorem simple_second (A : Euc d →L[ℝ] Euc d)
    (hs : Module.finrank ℝ (eigenspace Ω k) = 1) :
    ∃ (u w : zeroGraph Ω) (C : ℝ), UnitMode Ω k u ∧ Corrector A k u w ∧
      HasDerivAt (eigen Ω A k) (linearTerm Ω A u u) 0 ∧
      HasDerivAt (deriv (eigen Ω A k)) (curvature A u w) 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), |(eigen Ω A k t - 2*level Ω k + eigen Ω A k (-t))/t^2 -
        curvature A u w| ≤ C*t := by
  obtain ⟨a,b,iso⟩ := simple_isolated hs
  obtain ⟨c,gap⟩ := iso.relative
  obtain ⟨u,w,hu,hw,hd,hd'⟩ := second A iso
  refine ⟨u,w,2*cubicConstant (level Ω k) ‖A‖ c,hu,hw,hd,hd',?_⟩
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 6 * |t| * ‖A‖ < c :=
    (show Continuous (fun t : ℝ => 6 * |t| * ‖A‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using gap.pos))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, 2*speed (level Ω k) ‖A‖ * |t| < stability (level Ω k) c :=
    (show Continuous (fun t : ℝ => 2*speed (level Ω k) ‖A‖ * |t|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using stability_pos (level_pos Ω k) gap.pos))
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds] with t ht h₁' h₂'
  rw [← hd'.deriv]
  exact centered iso gap h₁'.le h₂'.le ht

end Motion
end ShapeAnalysis.SpecGeo
