import ShapeAnalysis.Spectrum.ProjectionGap
import ShapeAnalysis.Spectrum.Comparison

/-! Splitting off one simple Dirichlet level in the min-max principle. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev Set
namespace ShapeAnalysis.SpecGeo
variable {d : ℕ} {Ω : EuclideanDomain d} {k : SpectralIndex}
  {a b : ℝ} {u : zeroGraph Ω}

/-- The window (a,b] contains exactly the requested rank, strictly inside. -/
structure IsolatedLevel (Ω : EuclideanDomain d) (k : SpectralIndex) (a b : ℝ) : Prop where
  left : a < level Ω k
  right : level Ω k < b
  before : (compactProblem Ω).countLE a + 1 = k.val
  through : (compactProblem Ω).countLE b = k.val

/-- A real eigenfunction with unit mass. -/
structure UnitMode (Ω : EuclideanDomain d) (k : SpectralIndex) (u : zeroGraph Ω) : Prop where
  unit : ‖valueZero Ω u‖ = 1
  equation (v : zeroGraph Ω) :
    inner ℝ (gradZero Ω u) (gradZero Ω v) = level Ω k * inner ℝ (valueZero Ω u) (valueZero Ω v)

theorem unitMode_exists (Ω : EuclideanDomain d) (k : SpectralIndex) :
    ∃ u, UnitMode Ω k u := by
  obtain ⟨v,hv,he⟩ := (compactProblem Ω).spectralTheorem.realized ⟨k,valid Ω k⟩
  change valueZero Ω v ≠ 0 at hv
  refine ⟨‖valueZero Ω v‖⁻¹ • v,?_,?_⟩
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · intro w
    have h : inner ℝ (gradZero Ω v) (gradZero Ω w) =
        level Ω k * inner ℝ (valueZero Ω v) (valueZero Ω w) := he w
    rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_left,h,mul_left_comm]

theorem UnitMode.energy (hu : UnitMode Ω k u) : ‖gradZero Ω u‖^2 = level Ω k := by
  simpa only [real_inner_self_eq_norm_sq,hu.unit,one_pow,mul_one] using hu.equation u

namespace IsolatedLevel

theorem of_neighbors (Ω : EuclideanDomain d) (n : ℕ)
    (hp : ∀ h : 0 < n, level Ω ⟨n,h⟩ ≤ a)
    (hk : level Ω ⟨n+1,by omega⟩ ∈ Ioo a b)
    (hn : b < level Ω ⟨n+2,by omega⟩) :
    IsolatedLevel Ω ⟨n+1,by omega⟩ a b := by
  let P := compactProblem Ω
  have hlo : n ≤ P.countLE a := by
    rcases Nat.eq_zero_or_pos n with rfl|h
    · exact Nat.zero_le _
    · exact (P.level_le_iff ⟨⟨n,h⟩,valid Ω _⟩ a).mp (hp h)
  have hhi : ¬ n+1 ≤ P.countLE a :=
    fun h => hk.1.not_ge ((P.level_le_iff ⟨⟨n+1,by omega⟩,valid Ω _⟩ a).mpr h)
  have hl : n+1 ≤ P.countLE b :=
    (P.level_le_iff ⟨⟨n+1,by omega⟩,valid Ω _⟩ b).mp hk.2.le
  have hu : ¬ n+2 ≤ P.countLE b :=
    fun h => hn.not_ge ((P.level_le_iff ⟨⟨n+2,by omega⟩,valid Ω _⟩ b).mpr h)
  exact ⟨hk.1,hk.2,show P.countLE a + 1 = n+1 by omega,show P.countLE b = n+1 by omega⟩

variable (h : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u)
include h

theorem dimension : Module.finrank ℝ (Cluster.window (compactProblem Ω) a b) = 1 := by
  have hh := Cluster.window_dimension (compactProblem Ω) (h.left.le.trans h.right.le)
  rw [h.through,← h.before] at hh
  exact Nat.add_left_cancel hh

include hu

theorem line :
    Submodule.span ℝ {valueZero Ω u} = Cluster.window (compactProblem Ω) a b := by
  have hu' : valueZero Ω u ≠ 0 := norm_ne_zero_iff.mp (hu.unit ▸ one_ne_zero)
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_
  · exact eigenspace_le_window Ω k ⟨h.left,h.right.le⟩ ⟨u,hu.equation,rfl⟩
  · rw [h.dimension,finrank_span_singleton hu']

private theorem scalar {x : zeroGraph Ω}
    (hx : valueZero Ω x ∈ Cluster.window (compactProblem Ω) a b) :
    ∃ c : ℝ, c • u = x := by
  rw [← h.line hu] at hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨c, Pullback.value_injective Ω (by rw [map_smul,hc])⟩

/-- Below the top of the window, all other components lie below a. -/
theorem low_split {x : zeroGraph Ω} (hx : x ∈ (compactProblem Ω).spectralBand (Iic b)) :
    ∃ (c : ℝ) (w : zeroGraph Ω), x = c • u + w ∧
      inner ℝ (valueZero Ω u) (valueZero Ω w) = 0 ∧
      ‖gradZero Ω w‖^2 ≤ a * ‖valueZero Ω w‖^2 := by
  let P := compactProblem Ω
  obtain ⟨w,hw,ho⟩ := Cluster.split P a x
  have hs : P.spectralBand (Iic a) ≤ P.spectralBand (Iic b) :=
    P.band_mono (Iic_subset_Iic.mpr (h.left.le.trans h.right.le))
  obtain ⟨c,hc⟩ := h.scalar hu (x := x-w)
    ⟨⟨x-w, (P.spectralBand (Iic b)).sub_mem hx (hs hw), rfl⟩,ho⟩
  refine ⟨c,w,by rw [hc,sub_add_cancel],?_,?_⟩
  · have hi : valueZero Ω u ∈ (P.massBand a)ᗮ :=
      (eigenspace_le_window Ω k ⟨h.left,h.right.le⟩ ⟨u,hu.equation,rfl⟩).2
    exact (Submodule.mem_orthogonal' _ _).mp hi _ ⟨w,hw,rfl⟩
  · rw [← real_inner_self_eq_norm_sq]
    exact P.band_bound (s := Iic a) (r := a) (fun _ h => h) hw

/-- After excluding the lower modes, the remainder has energy at least b. -/
theorem high_split {x : zeroGraph Ω} (hx : valueZero Ω x ∈ ((compactProblem Ω).massBand a)ᗮ) :
    ∃ (c : ℝ) (w : zeroGraph Ω), x = c • u + w ∧
      inner ℝ (valueZero Ω u) (valueZero Ω w) = 0 ∧
      b * ‖valueZero Ω w‖^2 ≤ ‖gradZero Ω w‖^2 := by
  let P := compactProblem Ω
  obtain ⟨y,hy,ho⟩ := Cluster.split P b x
  have hs : P.massBand a ≤ P.massBand b :=
    Submodule.map_mono (P.band_mono (Iic_subset_Iic.mpr (h.left.le.trans h.right.le)))
  have hv := (P.massBand a)ᗮ.sub_mem hx (Submodule.orthogonal_le hs ho)
  change valueZero Ω x - valueZero Ω (x-y) ∈ _ at hv
  rw [map_sub, sub_sub_cancel] at hv
  obtain ⟨c,hc⟩ := h.scalar hu (x := y) ⟨⟨y, hy, rfl⟩,hv⟩
  refine ⟨c,x-y,by rw [hc,add_sub_cancel],?_,?_⟩
  · exact (Submodule.mem_orthogonal _ _).mp ho _
      (eigenspace_le_window Ω k ⟨h.left,h.right.le⟩ ⟨u,hu.equation,rfl⟩).1
  · obtain ⟨s,hs',hg⟩ := P.complement_gap b
    rw [← real_inner_self_eq_norm_sq (x := gradZero Ω (x-y))]
    exact (mul_le_mul_of_nonneg_right hs'.le (sq_nonneg _)).trans (hg _ ho)

end IsolatedLevel
end ShapeAnalysis.SpecGeo
