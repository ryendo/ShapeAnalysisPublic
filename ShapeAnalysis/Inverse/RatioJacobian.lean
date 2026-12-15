import ShapeAnalysis.Certificates.ShapeDerivative
import ShapeAnalysis.Inverse.Inverse

/-! Certifying local recovery from two ratios in a base-preserving chart. -/
open Filter Topology Intval2Lean SpectralGeometry
namespace ShapeAnalysis

/-- A one-point estimate for a differentiable observation on a finite-dimensional space. -/
theorem stable_at_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} (hf : HasFDerivAt f L 0) (hi : Function.Injective L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 0, ‖z‖ ≤ C * dist (f z) (f 0) := by
  obtain ⟨K,hK,h⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have hk : 0 < (K:ℝ) := hK
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hf.isLittleO.bound (show 0 < 1/(2*(K:ℝ)) by positivity)] with x hx
  simp only [sub_zero] at hx
  have hb := h.le_mul_dist x 0
  simp only [map_zero,dist_zero_right,ContinuousLinearMap.coe_coe] at hb
  have he := norm_le_norm_sub_add (L x) (f x - f 0)
  rw [norm_sub_rev] at he
  have hm := hb.trans (mul_le_mul_of_nonneg_left (he.trans
    (add_le_add_left hx _)) hk.le)
  rw [dist_eq_norm]
  field_simp at hm
  linarith

namespace Triangle

/-- Each row is the logarithmic derivative of the corresponding ratio. -/
noncomputable def relative (T : Triangle) (k : SpectralIndex) (j : Fin 2) :=
  T.slope k j / T.eigenvalue k - T.slope 1 j / T.eigenvalue 1

noncomputable def logRatioDet (T : Triangle) :=
  T.relative 2 0 * T.relative 3 1 - T.relative 2 1 * T.relative 3 0

noncomputable def ratioMap (T : Triangle) (z : Plane) := (T.vary z).ratios

variable {T : Triangle}

private theorem row_zero (k : SpectralIndex) {z : Plane}
    (h₁ : DifferentiableAt ℝ (fun p => (T.vary p).eigenvalue 1) 0)
    (hk : DifferentiableAt ℝ (fun p => (T.vary p).eigenvalue k) 0)
    {L : Plane →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun p => (T.vary p).eigenvalue k / (T.vary p).eigenvalue 1) L 0)
    (hz : L z = 0) :
    z 0 * T.relative k 0 + z 1 * T.relative k 1 = 0 := by
  have hm := hL.mul h₁.hasFDerivAt
  rw [show (fun p => (T.vary p).eigenvalue k / (T.vary p).eigenvalue 1) *
      (fun p => (T.vary p).eigenvalue 1) = (fun p => (T.vary p).eigenvalue k) from
        funext (fun p => div_mul_cancel₀ _ ((T.vary p).eigenvalue_pos 1).ne')] at hm
  have e := DFunLike.congr_fun (hk.hasFDerivAt.unique hm) z
  simp only [add_apply,smul_apply,smul_eq_mul,
    hz,mul_zero,add_zero,vary_zero] at e
  rw [FEM.split z] at e
  simp only [map_add,map_smul,smul_eq_mul] at e
  unfold relative slope
  have ha := (T.eigenvalue_pos 1).ne'
  have hb := (T.eigenvalue_pos k).ne'
  field_simp at e ⊢
  linear_combination e

theorem ratioMap_derivative
    (h₁ : DifferentiableAt ℝ (fun p => (T.vary p).eigenvalue 1) 0)
    (h₂ : DifferentiableAt ℝ (fun p => (T.vary p).eigenvalue 2) 0)
    (h₃ : DifferentiableAt ℝ (fun p => (T.vary p).eigenvalue 3) 0)
    (hd : T.logRatioDet ≠ 0) :
    DifferentiableAt ℝ T.ratioMap 0 ∧ Function.Injective (fderiv ℝ T.ratioMap 0) := by
  have hp := ((T.vary 0).eigenvalue_pos 1).ne'
  have h : DifferentiableAt ℝ T.ratioMap 0 := by
    have hi := h₁.inv hp
    unfold ratioMap ratios
    simp only [div_eq_mul_inv]
    exact ((h₂.mul hi).hasFDerivAt.prodMk (h₃.mul hi).hasFDerivAt).differentiableAt
  refine ⟨h,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro z hz
  have e := row_zero 2 (z := z) h₁ h₂ h.hasFDerivAt.fst (congrArg Prod.fst hz)
  have f := row_zero 3 (z := z) h₁ h₃ h.hasFDerivAt.snd (congrArg Prod.snd hz)
  have h₀ : z 0 = 0 := by
    apply mul_left_cancel₀ hd
    unfold logRatioDet
    linear_combination T.relative 3 1 * e - T.relative 2 1 * f
  have h₁' : z 1 = 0 := by
    apply mul_left_cancel₀ hd
    unfold logRatioDet
    linear_combination - T.relative 3 0 * e + T.relative 2 0 * f
  rw [FEM.split z,h₀,h₁',zero_smul,zero_smul,add_zero]

def StableAtCenter (T : Triangle) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 0, ‖z‖ ≤ C * dist (T.vary z).ratios T.ratios

theorem StableAtCenter.unique (h : T.StableAtCenter) :
    ∀ᶠ z in 𝓝 0, (T.vary z).ratios = T.ratios → z = 0 := by
  obtain ⟨C,_,hc⟩ := h
  filter_upwards [hc] with z hz he
  simpa [he] using hz

namespace Reading

private def product (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

private theorem corners (a b : Box) : Box.MulOK a b (product a b) := by
  simp [Box.MulOK,Box.ContainsRat,product]

private def diff (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩

private def normalized (p : Reading) (j : Fin 2) : Box :=
  product (p.rates j) ⟨p.value.hi⁻¹,p.value.lo⁻¹⟩

/-- Enclose one entry in the Jacobian of the logarithmic ratios. -/
def row (p q : Reading) (j : Fin 2) : Box := diff (q.normalized j) (p.normalized j)

def determinant (p q r : Reading) : Box :=
  diff (product (row p q 0) (row p r 1)) (product (row p q 1) (row p r 0))

variable {p q r : Reading} {k : SpectralIndex}

private theorem normalized_holds (hp : p.Holds T k) (h : 0 < p.value.lo) (j : Fin 2) :
    (p.normalized j).Holds (T.slope k j / T.eigenvalue k) :=
  Box.divide (hp.2.2 j) hp.1 ⟨.inl h,corners _ _⟩

theorem row_holds (hp : p.Holds T 1) (hq : q.Holds T k)
    (h : 0 < p.value.lo) (h' : 0 < q.value.lo) (j : Fin 2) :
    (row p q j).Holds (T.relative k j) :=
  Box.holds_sub (normalized_holds hq h' j) (normalized_holds hp h j) ⟨le_rfl,le_rfl⟩

theorem determinant_holds (hp : p.Holds T 1) (hq : q.Holds T 2) (hr : r.Holds T 3)
    (h : 0 < p.value.lo ∧ 0 < q.value.lo ∧ 0 < r.value.lo) :
    (determinant p q r).Holds T.logRatioDet := by
  have x := row_holds hp hq h.1 h.2.1
  have y := row_holds hp hr h.1 h.2.2
  exact Box.holds_sub (Box.holds_mul (x 0) (y 1) (corners _ _))
    (Box.holds_mul (x 1) (y 0) (corners _ _)) ⟨le_rfl,le_rfl⟩

theorem stable (hp : p.Holds T 1) (hq : q.Holds T 2) (hr : r.Holds T 3)
    (hd : T.logRatioDet ≠ 0) : T.StableAtCenter := by
  obtain ⟨h,hi⟩ := ratioMap_derivative hp.2.1 hq.2.1 hr.2.1 hd
  simpa only [StableAtCenter,ratioMap,vary_zero] using stable_at_zero h.hasFDerivAt hi

end Reading
end Triangle
end ShapeAnalysis
