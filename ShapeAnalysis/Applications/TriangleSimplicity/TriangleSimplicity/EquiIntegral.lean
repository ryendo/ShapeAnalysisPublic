import TriangleSimplicity.Frame

/-! Area measure in simplex coordinates. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

namespace Integral

def chart (s t : ℝ) := point (t/2+s) (h*t)

theorem chart_inside (s t) :
    chart s t ∈ region E ↔ t ∈ Ioo (0:ℝ) 1 ∧ s ∈ Ioo (0:ℝ) (1-t) := by
  have hw : w (chart s t) = π*t := by
    rw [w_eq,chart,point_one,j]; have := hpos; field_simp
  have hz : 3*z (chart s t) = π*(t+2*s) := by
    rw [z_eq,chart,point_zero,k]; ring
  rw [inside,hw,hz,← mul_add,mul_comm 2 π,mul_pos_iff_of_pos_left pi_pos,
    mul_lt_mul_iff_right₀ pi_pos,mul_lt_mul_iff_right₀ pi_pos]
  simp only [mem_Ioo]
  constructor <;> rintro ⟨a,b,c⟩
  · exact ⟨⟨a,by linarith⟩,by linarith,by linarith⟩
  exact ⟨a.1,by linarith,by linarith⟩

theorem continuous_int {f : Plane → ℂ} (hf : Continuous f) : Integrable f Ω.measure :=
  (integrable_norm_iff hf.aestronglyMeasurable).mp (int_cont Ω hf.norm)

theorem slices {f : Plane → ℂ} (hf : Continuous f) :
    (∫ x, f x ∂Ω.measure) = (h:ℂ) * ∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..(1-t), f (chart s t) := by
  let U := region E
  let g := U.indicator f
  let e := fun z : ℝ × ℝ => point z.1 z.2
  have hm : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  have hu : MeasurableSet U := Ω.carrier.isOpen.measurableSet
  have hi : Integrable g volume := (integrable_indicator_iff hu).mpr (continuous_int hf)
  have hg : (∫ z, g z) = ∫ z, (g ∘ e) z := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  have scale (H : ℝ → ℂ) : (∫ t, H t) = (h:ℂ) * ∫ t, H (h*t) := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hpos),Complex.real_smul,
      Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),one_mul]
  change (∫ x in U, f x) = _
  rw [← integral_indicator hu,hg,show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_symm _ ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi),
    scale,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,← integral_indicator measurableSet_Ioo]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_add_left_eq_self (fun s => (g ∘ e) (s,h*t)) (t/2)]
  change (∫ s, g (chart s t)) = _
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem ht,intervalIntegral.integral_of_le (by linarith [ht.2] : (0:ℝ) ≤ 1-t),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    simp only [g,U,indicator,chart_inside,ht,true_and]
  rw [indicator_of_notMem ht]
  have ho (s) : chart s t ∉ U := fun hs => ht ((chart_inside s t).mp hs).1
  simp only [g,indicator_of_notMem (ho _),integral_zero]

end Integral
end TriangleSimplicity.Equi
