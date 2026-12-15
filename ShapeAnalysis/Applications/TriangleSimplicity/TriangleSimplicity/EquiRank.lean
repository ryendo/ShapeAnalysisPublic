import TriangleSimplicity.EquiBound

/-! Nonvanishing and independence from point evaluations in the open triangle. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open ClosedDomain

theorem eval_zero {g : C(X,ℝ)} (hg : toL2 Ω g = 0) {p : Plane → ℝ}
    (hp : Continuous p) (e : ∀ x : X, g x = p x) {x} (hx : x ∈ region E) : p x = 0 := by
  have a := agrees Ω g p e
  rw [hg] at a
  exact Measure.eqOn_of_ae_eq (μ := volume) (s := (Ω.carrier : Set Plane))
    (a.symm.trans (Lp.coeFn_zero ℝ 2 _)) hp.continuousOn continuousOn_const
    (by rw [Ω.carrier.isOpen.interior_eq]; exact subset_closure) hx

theorem eval_vec (r m n) (he : vec r m n = 0) {x} (hx : x ∈ region E) : mode r m n x = 0 :=
  eval_zero he (smooth_mode r m n).continuous (fun _ => rfl) hx

theorem probe (a b : ℝ) :
    z (point a (b*h)) = k*a ∧ w (point a (b*h)) = π*b := by
  rw [z_eq,w_eq,point_zero,point_one,j]
  have := hpos
  exact ⟨rfl,by field_simp⟩

def p := point (1/4) (1/6*h)
def q := point (1/2) (1/2*h)

theorem coords_p : z p = π/6 ∧ w p = π/6 := by
  obtain ⟨a,b⟩ := probe (1/4) (1/6)
  unfold p; rw [a,b,k]; constructor <;> ring

theorem coords_q : z q = π/3 ∧ w q = π/2 := by
  obtain ⟨a,b⟩ := probe (1/2) (1/2)
  unfold q; rw [a,b,k]; constructor <;> ring

theorem inside_p : p ∈ region E := by
  rw [inside,coords_p.1,coords_p.2]
  exact ⟨by positivity,by linarith [pi_pos],by linarith [pi_pos]⟩
theorem inside_q : q ∈ region E := by
  rw [inside,coords_q.1,coords_q.2]
  exact ⟨by positivity,by linarith [pi_pos],by linarith [pi_pos]⟩

theorem doublet (x) : F 2 1 x = tr x*(base x:ℂ) := by
  have e := shift x 0 0
  rw [zero_left,zero_right,add_zero,add_zero,ground] at e
  exact e.symm

theorem tr_p : tr p = 2 := by
  have e : A p = π/3 := by change z p + w p = _; rw [coords_p.1,coords_p.2]; ring
  have f : B p = 0 := by change z p - w p = _; rw [coords_p.1,coords_p.2,sub_self]
  have g : C p = -(π/3) := by change -2*z p = _; rw [coords_p.1]; ring
  rw [tr,e,f,g,ph_zero,add_right_comm,ph_pair,cos_pi_div_three]
  norm_num

theorem tr_q : (tr q).im < 0 := by
  have e : ph (A q) + ph (B q) = 0 := by
    change ph (z q+w q) + ph (z q-w q) = _
    rw [sub_eq_add_neg,ph_add,ph_add,← mul_add,ph_pair,coords_q.2,cos_pi_div_two]
    simp
  have f : C q = -(2*π/3) := by change -2*z q = _; rw [coords_q.1]; ring
  rw [tr,e,zero_add,f,ph_im,sin_neg]
  exact neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))

theorem base_ne : vec false 1 1 ≠ 0 := by
  intro h
  have e := eval_vec _ _ _ h inside_p
  change (F 1 1 p).re = 0 at e
  rw [ground,Complex.ofReal_re] at e
  exact (positive _ inside_p).ne' e

theorem independent : LinearIndependent ℝ ![vec false 2 1,vec true 2 1] := by
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have e := eval_vec true 2 1 h inside_q
    change (F 2 1 q).im = 0 at e
    rw [doublet,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] at e
    exact (mul_neg_of_neg_of_pos tr_q (positive q inside_q)).ne e
  intro a ha
  have hz : toL2 Ω (a • fn true 2 1 - fn false 2 1) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]; exact ha
  have e := eval_zero hz (((smooth_mode true 2 1).continuous.const_smul a).sub
    (smooth_mode false 2 1).continuous) (fun _ => rfl) inside_p
  change a * (F 2 1 p).im - (F 2 1 p).re = 0 at e
  rw [doublet,tr_p,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re] at e
  norm_num at e
  linarith [positive p inside_p]

theorem fourth_ne : vec false 2 2 ≠ 0 := by
  let x := (1/2:ℝ) • p
  have hx : x ∈ region E := by
    rw [inside]
    simp only [x,map_smul,smul_eq_mul,coords_p.1,coords_p.2]
    exact ⟨by positivity,by linarith [pi_pos],by linarith [pi_pos]⟩
  have a (f g : Form) : M 2 2 (f x) (g x) = M 1 1 (f p) (g p) := by
    simp [x,M]
  have b : F 2 2 x = F 1 1 p := by simp only [F,D,a]
  intro he
  have e := eval_vec _ _ _ he hx
  change (F 2 2 x).re = 0 at e
  rw [b,ground,Complex.ofReal_re] at e
  exact (positive _ inside_p).ne' e

end TriangleSimplicity.Equi
