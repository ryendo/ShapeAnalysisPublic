import TriangleSimplicity.FirstSign
noncomputable section
open ShapeAnalysis ShapeAnalysis.FEM ShapeAnalysis.Triangle
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.First

variable {T : Triangle}

/-- Every first-level minimizer has constant weak sign, even in the
absence of any regularity information on its representative. -/
theorem sign {u : zeroGraph (domain T)}
    (h : ‖gradZero (domain T) u‖^2 = eigenvalue T 1 * ‖valueZero (domain T) u‖^2) :
    (∀ᵐ x ∂(domain T).measure, valueZero (domain T) u x ≤ 0) ∨
    (∀ᵐ x ∂(domain T).measure, 0 ≤ valueZero (domain T) u x) := by
  let Ω := domain T
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (SpecGeo.Pullback.dense Ω u)
  choose f hf using hw
  have hv := ((valueZero Ω).continuous.tendsto _).comp ht
  obtain ⟨s,hs,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂Ω.measure, ∀ i, valueZero Ω (w i) x = f i x := by
    apply ae_all_iff.mpr
    intro i
    rw [← hf i]
    exact valTest_ae Ω (f i)
  apply one_sign (T := T) (fun n => f (s n))
  · filter_upwards [he,ha] with x hx hy
    exact hy.congr (fun n => hx (s n))
  intro k
  have hg := (((gradZero Ω).continuous.tendsto _).comp
    ((tendsto_const_nhds (x := k)).smul (ht.comp hs.tendsto_atTop))).norm.pow 2
  have hm := (((valueZero Ω).continuous.tendsto _).comp
    ((tendsto_const_nhds (x := k)).smul (ht.comp hs.tendsto_atTop))).norm.pow 2
  have hd := hg.sub (hm.const_mul (SpecGeo.level Ω 1))
  have eq : ‖gradZero Ω (k • u)‖^2 - SpecGeo.level Ω 1 * ‖valueZero Ω (k • u)‖^2 = 0 := by
    rw [map_smul,map_smul,norm_smul,norm_smul,mul_pow,mul_pow]
    change ‖k‖^2 * ‖gradZero (domain T) u‖^2 - eigenvalue T 1 * (‖k‖^2 * ‖valueZero (domain T) u‖^2) = 0
    rw [h]; ring
  rw [eq] at hd
  filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [dir_eq,total_eq]
  change ‖gradZero Ω (k • w (s n))‖^2 - SpecGeo.level Ω 1 * ‖valueZero Ω (k • w (s n))‖^2 < 1 at hn
  rw [← hf,← map_smul] at hn
  exact hn.le

def mean (Ω : SpectralGeometry.EuclideanDomain 2) : zeroGraph Ω →ₗ[ℝ] ℝ where
  toFun u := ∫ x, valueZero Ω u x ∂Ω.measure
  map_add' u v := by
    rw [map_add]
    exact (integral_congr_ae (Lp.coeFn_add _ _)).trans (integral_add
      ((Lp.memLp (valueZero Ω u)).integrable (by norm_num)) ((Lp.memLp (valueZero Ω v)).integrable (by norm_num)))
  map_smul' c u := by
    rw [map_smul]
    exact (integral_congr_ae (Lp.coeFn_smul _ _)).trans (integral_smul c _)

theorem mean_injective_at_min {u : zeroGraph (domain T)}
    (h : ‖gradZero (domain T) u‖^2 = eigenvalue T 1 * ‖valueZero (domain T) u‖^2)
    (hz : mean (domain T) u = 0) : u = 0 := by
  let Ω := domain T
  let v := valueZero Ω u
  have hi : Integrable (⇑v) Ω.measure := (Lp.memLp v).integrable (by norm_num)
  change (∫ x, v x ∂Ω.measure) = 0 at hz
  have hv : ⇑v =ᵐ[Ω.measure] 0 := by
    rcases sign (T := T) h with hn|hp
    · have he : (∫ x, -v x ∂Ω.measure) = 0 := by rw [integral_neg,hz,neg_zero]
      have e := (integral_eq_zero_iff_of_nonneg_ae
        (f := fun x => -v x) (hn.mono fun _ hx => neg_nonneg.mpr hx) hi.neg).mp he
      filter_upwards [e] with x hx
      exact neg_eq_zero.mp hx
    exact (integral_eq_zero_iff_of_nonneg_ae hp hi).mp hz
  apply (map_eq_zero_iff _ (SpecGeo.Pullback.value_injective Ω)).mp
  exact Lp.ext (hv.trans (Lp.coeFn_zero ℝ 2 Ω.measure).symm)

/-- The first Dirichlet gap is strict for every nondegenerate planar
triangle, with no exception for the equilateral shape. -/
theorem gap (T : Triangle) : eigenvalue T 1 < eigenvalue T 2 := by
  let Ω := domain T
  obtain ⟨L,hL⟩ := SpecGeo.attained Ω 2
  let A := (mean Ω).comp L.carrier.subtype
  have hn : ¬Function.Injective A := by
    intro hi
    have le := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin,Module.finrank_self] at le
    exact (by decide : ¬ (2:ℕ) ≤ 1) le
  obtain ⟨v,w,he,hw⟩ := Function.not_injective_iff.mp hn
  let z := v-w
  have hx : z ≠ 0 := sub_ne_zero.mpr hw
  have hv : (z : zeroGraph Ω) ≠ 0 := fun e => hx (Subtype.ext e)
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff _ (SpecGeo.Pullback.value_injective Ω)).mpr hv)
  have hu := hL z hx
  rw [SpecGeo.Pullback.quotient,div_le_iff₀ (sq_pos_of_pos hp)] at hu
  by_contra! hab
  have hl : SpecGeo.level Ω 1 * ‖valueZero Ω z‖^2 ≤ ‖gradZero Ω z‖^2 := by
    have hh := SpecGeo.level_one_le (‖valueZero Ω z‖⁻¹ • (z : zeroGraph Ω)) (by
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_pow,inv_pow,
      ← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hh
    exact hh
  apply hv
  apply mean_injective_at_min (T := T)
  · exact le_antisymm (hu.trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _))) hl
  · change A (v-w) = 0
    rw [map_sub,he,sub_self]

theorem simple (T : Triangle) :
    Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) (eigenvalue T 1)) = 1 := by
  let P := SpecGeo.compactProblem (domain T)
  let r := eigenvalue T 1
  have hi : eigenvalue T 2 ≤ r ↔ 2 ≤ P.countLE r :=
    P.level_le_iff ⟨2, SpecGeo.valid _ _⟩ r
  have hk : P.countLT r < 1 ∧ 1 ≤ P.countLE r :=
    (P.level_eq_iff ⟨1, SpecGeo.valid _ _⟩ r).mp rfl
  have hj : P.countLE r = P.countLT r +
      Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) r) := P.band_jump r
  have hn := mt hi.mpr (gap T).not_ge
  change Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) r) = 1
  omega

end TriangleSimplicity.First

namespace TriangleSimplicity

theorem simple_iff_upper_gap (T : Triangle) :
    SimpleSecond T ↔ eigenvalue T 2 < eigenvalue T 3 := by
  rw [simple_iff, Gaps, and_iff_right (First.gap T)]

end TriangleSimplicity
