import ShapeAnalysis.Variation.Affine

/-! Two-sided separation of the entire eigenspace, including all copies of a level. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

/-- Strict lower and upper neighbours of the full block. -/
structure BlockGap (Ω : EuclideanDomain d) (k : SpectralIndex) (a b κ : ℝ) : Prop
    extends RelativeGap (level Ω k) a b κ where
  left : a < level Ω k
  below : (compactProblem Ω).spectralBand (Iio (level Ω k)) ≤
    (compactProblem Ω).spectralBand (Iic a)
  above : ∀ x, valueZero Ω x ∈ ((compactProblem Ω).massBand (level Ω k))ᗮ →
    b * ‖valueZero Ω x‖^2 ≤ ‖gradZero Ω x‖^2

theorem blockGap_exists (Ω : EuclideanDomain d) (k : SpectralIndex) :
    ∃ a b κ, BlockGap Ω k a b κ := by
  let P := compactProblem Ω
  obtain ⟨a,ha,hl⟩ := P.lower_band_gap (level Ω k)
  obtain ⟨b,hb,hh⟩ := P.complement_gap (level Ω k)
  let l := level Ω k
  have hp := (level_pos Ω k).trans hb
  let c := min 1 (min ((l-a)/(2*b)) ((b-l)/(2*b)))
  have hc : 0 < c :=
    lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr ha) (by positivity))
      (div_pos (sub_pos.mpr hb) (by positivity)))
  have hm : c ≤ min ((l-a)/(2*b)) ((b-l)/(2*b)) := min_le_right _ _
  refine ⟨a,b,c,⟨hc,min_le_left _ _,?_,?_⟩,ha,hl,fun x hx => ?_⟩
  · have ht : l+a ≤ 2*b := by unfold l; linarith
    have h := (mul_le_mul_of_nonneg_left ht hc.le).trans
      ((le_div_iff₀ (by positivity)).mp (hm.trans (min_le_left _ _)))
    unfold l at h
    linarith only [h]
  · have ht : l+b ≤ 2*b := by unfold l; linarith
    have h := (mul_le_mul_of_nonneg_left ht hc.le).trans
      ((le_div_iff₀ (by positivity)).mp (hm.trans (min_le_right _ _)))
    unfold l at h
    linarith only [h]
  · rw [← real_inner_self_eq_norm_sq (x := gradZero Ω x)]
    exact hh x hx

/-- The solution space in the form domain, before the mass embedding. -/
abbrev modes (Ω : EuclideanDomain d) (k : SpectralIndex) :=
  variationalSolutionSpace (problem Ω) (level Ω k)

theorem mode_energy {x : zeroGraph Ω} (hx : x ∈ modes Ω k) :
    ‖gradZero Ω x‖^2 = level Ω k * ‖valueZero Ω x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact hx x

theorem mass_pos {x : zeroGraph Ω} (hx : x ≠ 0) : 0 < ‖valueZero Ω x‖^2 :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (Pullback.value_injective Ω)).mpr hx))

namespace BlockGap
variable (gap : BlockGap Ω k a b κ)
include gap

theorem count : (compactProblem Ω).countLE a = (compactProblem Ω).countLT (level Ω k) := by
  have h := le_antisymm ((compactProblem Ω).band_mono (Iic_subset_Iio.mpr gap.left)) gap.below
  unfold CompactVariationalEigenproblem.countLE CompactVariationalEigenproblem.countLT
  rw [h]

theorem window_eq : Cluster.window (compactProblem Ω) a (level Ω k) = eigenspace Ω k := by
  have h := Cluster.window_dimension (compactProblem Ω) gap.left.le
  rw [gap.count] at h
  exact (Submodule.eq_of_le_of_finrank_le (eigenspace_le_window Ω k ⟨gap.left,le_rfl⟩)
    (Nat.add_left_cancel (h.trans ((compactProblem Ω).band_jump _)) |>.le)).symm

theorem orth {x w : zeroGraph Ω} (hx : x ∈ modes Ω k)
    (hw : w ∈ (compactProblem Ω).spectralBand (Iic a)) :
    inner ℝ (valueZero Ω x) (valueZero Ω w) = 0 :=
  (Submodule.mem_orthogonal' _ _).mp
    ((eigenspace_le_window Ω k ⟨gap.left,le_rfl⟩ ⟨x,hx,rfl⟩).2) _ ⟨w,hw,rfl⟩

theorem high_mode {x z : zeroGraph Ω}
    (hx : valueZero Ω x ∈ ((compactProblem Ω).massBand a)ᗮ)
    (hz : z ∈ (compactProblem Ω).spectralBand (Iic (level Ω k)))
    (ho : valueZero Ω (x-z) ∈ ((compactProblem Ω).massBand (level Ω k))ᗮ) :
    z ∈ modes Ω k := by
  let P := compactProblem Ω
  have hs : P.massBand a ≤ P.massBand (level Ω k) :=
    Submodule.map_mono (P.band_mono (Iic_subset_Iic.mpr gap.left.le))
  have hv := (P.massBand a)ᗮ.sub_mem hx (Submodule.orthogonal_le hs ho)
  rw [map_sub,sub_sub_cancel] at hv
  have h : valueZero Ω z ∈ Cluster.window P a (level Ω k) := ⟨⟨z,hz,rfl⟩,hv⟩
  rw [gap.window_eq] at h
  obtain ⟨y,hy,he⟩ := h
  exact Pullback.value_injective Ω he ▸ hy

end BlockGap

/-- Projection onto all modes through r, lifted to the form domain. -/
def truncateBand (Ω : EuclideanDomain d) (r : ℝ) : zeroGraph Ω →ₗ[ℝ] zeroGraph Ω :=
  let P := compactProblem Ω
  let _ := P.massBand_finite r
  let F := (valueZero Ω).toLinearMap.comp (P.spectralBand (Iic r)).subtype
  let G := LinearEquiv.ofInjective F ((Pullback.value_injective Ω).comp
    (P.spectralBand (Iic r)).subtype_injective)
  let H : LinearMap.range F = P.massBand r := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  (P.spectralBand (Iic r)).subtype.comp (G.symm.toLinearMap.comp
    ((LinearEquiv.ofEq _ _ H.symm).toLinearMap.comp
    ((P.massBand r).orthogonalProjectionOnto.toLinearMap.comp (valueZero Ω).toLinearMap)))

theorem truncateBand_spec (Ω : EuclideanDomain d) (r : ℝ) (x : zeroGraph Ω) :
    truncateBand Ω r x ∈ (compactProblem Ω).spectralBand (Iic r) ∧
    valueZero Ω (x - truncateBand Ω r x) ∈ ((compactProblem Ω).massBand r)ᗮ := by
  let P := compactProblem Ω
  let _ := P.massBand_finite r
  constructor
  · exact Subtype.property _
  · rw [map_sub]
    have h : valueZero Ω (truncateBand Ω r x) = (P.massBand r).starProjection (valueZero Ω x) := by
      unfold truncateBand
      dsimp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
      let F := (valueZero Ω).toLinearMap.comp (P.spectralBand (Iic r)).subtype
      let G := LinearEquiv.ofInjective F ((Pullback.value_injective Ω).comp
        (P.spectralBand (Iic r)).subtype_injective)
      let H : LinearMap.range F = P.massBand r := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl
      exact congrArg Subtype.val (G.apply_symm_apply
        ((LinearEquiv.ofEq _ _ H.symm) ((P.massBand r).orthogonalProjectionOnto (valueZero Ω x))))
    rw [h]
    exact (P.massBand r).sub_starProjection_mem_orthogonal _

end ShapeAnalysis.SpecGeo
