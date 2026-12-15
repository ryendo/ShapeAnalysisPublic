import ShapeAnalysis.Analysis.TriangleLoads

/-! Density for constant elliptic coefficients on the reference triangle. -/
noncomputable section
open MeasureTheory SpectralGeometry Set
namespace ShapeAnalysis.FEM.Reference.Form
variable (A : Form)

/-- The trace-free part is strictly smaller than the scalar part for
either sign of a definite matrix. -/
def Definite := A.u^2 + A.v^2 < A.t^2

theorem point_defect (f : Plane → ℝ) (x) :
    (A.t * identity.apply f x - A.apply f x)^2 ≤
      (A.u^2 + A.v^2) * (lap f x ^ 2 - 4 * hdet f x) := by
  rw [identity_apply]
  unfold apply lap hdet
  nlinarith only [sq_nonneg (A.v * (dd 0 (dd 0 f) x - dd 1 (dd 1 f) x) -
    A.u * (2 * dd 0 (dd 1 f) x))]

theorem load_defect {f} (hf : Core f) {g h : EuclideanL2 domain}
    (hg : ⇑g =ᵐ[domain.measure] identity.apply f)
    (hh : ⇑h =ᵐ[domain.measure] A.apply f) :
    ‖A.t • g - h‖^2 ≤ (A.u^2 + A.v^2) * ‖g‖^2 := by
  have he : ⇑(A.t • g - h) =ᵐ[domain.measure] fun x =>
      A.t * identity.apply f x - A.apply f x := by
    filter_upwards [Lp.coeFn_sub (A.t • g) h,Lp.coeFn_smul A.t g,hg,hh] with x hx hs ha hb
    rw [hx,Pi.sub_apply,hs,Pi.smul_apply,ha,hb,smul_eq_mul]
  rw [load_norm he,load_norm hg]
  conv_rhs => simp only [identity_apply,neg_sq]
  have hi : Integrable (fun x => lap f x ^ 2) domain.measure :=
    int_cont _ ((lap_cont hf.smooth).pow 2)
  have hj := (int_cont domain (hdet_cont hf.smooth)).const_mul 4
  have hk := (((continuous_const (y := A.t)).mul (identity.continuous hf)).sub (A.continuous hf)).pow 2
  refine (integral_mono (int_cont _ hk) ((hi.sub hj).const_mul _) (A.point_defect f)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_const_mul,integral_sub hi hj,integral_const_mul,hdet_zero hf.smooth hf.walls,
    mul_zero,sub_zero]

private theorem pairing {w : EuclideanL2 domain}
    (hw : ∀ h ∈ A.loads domain id, inner ℝ w h = 0)
    (g : EuclideanL2 domain) (hg : g ∈ identity.loads domain id) :
    (A.t * inner ℝ w g)^2 ≤ ‖w‖^2 * ((A.u^2 + A.v^2) * ‖g‖^2) := by
  obtain ⟨f,hf,hg⟩ := hg
  obtain ⟨h,hh⟩ := continuous_load domain (A.continuous hf)
  have hz := hw h ⟨f,hf,hh⟩
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (A.t • g - h)) 2
  rw [sq_abs,inner_sub_right,hz,sub_zero,real_inner_smul_right,mul_pow ‖w‖] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (A.load_defect hf hg hh) (sq_nonneg _))

/-- No small-distortion assumption on the affine map is needed. -/
theorem dense (hd : A.Definite) :
    Dense (A.loads domain id : Set (EuclideanL2 domain)) := by
  apply dense_loads_of_total
  intro w hw
  let S := {g : EuclideanL2 domain | (A.t * inner ℝ w g)^2 ≤
    ‖w‖^2 * ((A.u^2 + A.v^2) * ‖g‖^2)}
  have hs : IsClosed S := by unfold S; apply isClosed_le <;> fun_prop
  have he : w ∈ S := closure_minimal (fun g hg => A.pairing hw g hg) hs (identity_dense w)
  change (A.t * inner ℝ w w)^2 ≤ ‖w‖^2 * ((A.u^2 + A.v^2) * ‖w‖^2) at he
  rw [real_inner_self_eq_norm_sq,mul_pow] at he
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  unfold Definite at hd
  nlinarith only [he,mul_lt_mul_of_pos_right hd (show 0 < ‖w‖^4 by positivity)]

end ShapeAnalysis.FEM.Reference.Form
