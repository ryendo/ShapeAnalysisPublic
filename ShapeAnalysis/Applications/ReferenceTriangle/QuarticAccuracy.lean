import ShapeAnalysis.Applications.ReferenceTriangle.SineSpectrum
import ShapeAnalysis.Numerics.FEM.QuarticBounds

/-! Certified relative errors of the three discrete levels and a normalized
quartic approximation to the first Dirichlet eigenfunction. -/
noncomputable section
open Set Real MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix
namespace ShapeAnalysis.FEM.Reference.Quartic

def permille : Fin 3 → ℝ := ![74,215,270]

/-- The reported box is open, in units of one thousandth of the exact value. -/
theorem relative (i : Fin 3) {μ : ℝ} (h : (boxes i).Holds μ) :
    (μ / Triangle.eigenvalue frame.triangle (Verified.ordinal i) - 1) ∈
      Ioo (permille i / 1000) ((permille i + 1) / 1000) := by
  have hm := (Box.holds_iff_mem_Icc _ _).mp h
  have hp := Triangle.eigenvalue_pos frame.triangle (Verified.ordinal i)
  rw [mem_Ioo,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp,div_lt_iff₀ hp]
  have hl := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2
  have hu := pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2
  fin_cases i
  · erw [show Verified.ordinal (0:Fin 3) = 1 from rfl,Sine.exact_first]
    norm_num [boxes,permille] at hm ⊢
    constructor <;> linarith
  · erw [show Verified.ordinal (1:Fin 3) = 2 from rfl,Sine.exact_second]
    norm_num [boxes,permille] at hm ⊢
    constructor <;> linarith
  · erw [show Verified.ordinal (2:Fin 3) = 3 from rfl,Sine.exact_third]
    norm_num [boxes,permille] at hm ⊢
    constructor <;> linarith

theorem ranked_error (i : Fin 3) :
    ∃ v, Verified.OrderedRoots pencil v ∧
      (v i / Triangle.eigenvalue frame.triangle (Verified.ordinal i) - 1) ∈
        Ioo (permille i / 1000) ((permille i + 1) / 1000) := by
  obtain ⟨v,hv,he,hi⟩ := ranked i
  exact ⟨v,⟨hv,he⟩,relative i hi⟩

def coeff : Fin 3 → ℝ := ![8,0,-3]

def trial : Plane → ℝ := (√(34263/400:ℝ))⁻¹ • field coeff

theorem normalized :
    ∃ x : zeroGraph domain, ⇑(valueZero domain x) =ᵐ[domain.measure] trial ∧
      ‖valueZero domain x‖ = 1 ∧ ‖gradZero domain x‖^2 = 17440/2961 := by
  obtain ⟨y,hy,ha,hb⟩ := assembly coeff
  have e : ‖gradZero domain y‖^2 = 17658/35 := by
    rw [ha]
    simp [coeff,pencil,mulVec,dotProduct,Fin.sum_univ_three]
    norm_num
  have f : ‖valueZero domain y‖^2 = 34263/400 := by
    rw [hb]
    simp [coeff,pencil,mulVec,dotProduct,Fin.sum_univ_three]
    norm_num
  let a := (√(34263/400:ℝ))⁻¹
  have ha' : 0 < a := by unfold a; positivity
  refine ⟨a • y,?_,?_,?_⟩
  · rw [map_smul]
    refine (Lp.coeFn_smul a (valueZero domain y)).trans ?_
    filter_upwards [hy] with x hx
    exact congrArg (fun t : ℝ => a * t) hx
  · have hv := congrArg Real.sqrt f
    rw [Real.sqrt_sq (norm_nonneg _)] at hv
    rw [map_smul,norm_smul,Real.norm_of_nonneg ha'.le,hv]
    exact inv_mul_cancel₀ (by positivity : (√(34263/400:ℝ)) ≠ 0)
  rw [map_smul,norm_smul,Real.norm_of_nonneg ha'.le,mul_pow,e]
  unfold a
  rw [inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem eigenfunction_error :
    ∃ x u : zeroGraph domain, ⇑(valueZero domain x) =ᵐ[domain.measure] trial ∧
      ‖valueZero domain x‖ = 1 ∧ SpecGeo.GroundState domain u ∧
      ‖valueZero domain (u-x)‖^2 < 149/1000 ∧ ‖gradZero domain (u-x)‖^2 < 1283/1000 := by
  obtain ⟨x,hx,hn,he⟩ := normalized
  have hl : 5483/1000 ≤ SpecGeo.level domain 1 :=
    le_trans (by norm_num : (5483:ℝ)/1000 ≤ 548311355616/100000000000) Sine.interval.1
  have hg : 1096/100 ≤ Triangle.eigenvalue frame.triangle 2 := by
    rw [Sine.exact_second]
    linarith only [pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2]
  obtain ⟨u,hu,_,ha,hb⟩ := SpecGeo.groundState_error x hn hl he.le hg (by norm_num)
  exact ⟨x,u,hx,hn,hu,ha.trans_lt (by norm_num),hb.trans_lt (by norm_num)⟩

end ShapeAnalysis.FEM.Reference.Quartic
