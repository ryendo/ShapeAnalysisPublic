import TriangleSimplicity.MomentVariance

/-! A weighted polynomial Poincaré estimate for the unobserved mass. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

variable {f a b U D L w g k : H} {x y : ℝ} {r n : ℕ}

theorem Jet.bound (e : Jet f a b U D L) (s : Shape x y) (g k : H) :
    2*(inner ℝ g U+inner ℝ k D) - (inner ℝ a U+inner ℝ b D) ≤ coeff x y * Q x y g k := by
  have hi (p q : H) : Integrable (fun v => inner ℝ (p v) (q v)) Ω.measure :=
    L2.integrable_inner _ _
  have ha : Integrable (fun v => inner ℝ (g v) (U v) + inner ℝ (k v) (D v)) Ω.measure := (hi g U).add (hi k D)
  have hb : Integrable (fun v => inner ℝ (a v) (U v) + inner ℝ (b v) (D v)) Ω.measure := (hi a U).add (hi b D)
  have hc := (hi g g).const_mul (x^2+y)
  have hd := (hi g k).const_mul (2*x)
  have hcd : Integrable (fun v => (x^2+y)*inner ℝ (g v) (g v) - 2*x*inner ℝ (g v) (k v)) Ω.measure := hc.sub hd
  simp only [Q,L2.inner_def]
  rw [← integral_add (hi g U) (hi k D),← integral_add (hi a U) (hi b D),
    ← integral_const_mul,← integral_sub (ha.const_mul 2) hb,← integral_const_mul,
    ← integral_const_mul,← integral_sub hc hd,← integral_add hcd (hi k k),
    ← integral_const_mul]
  apply integral_mono_ae ((ha.const_mul 2).sub hb) ((hcd.add (hi k k)).const_mul _)
  have hm : ∀ᵐ p ∂Ω.measure, p ∈ region E :=
    ae_restrict_mem Ω.carrier.isOpen.measurableSet
  filter_upwards [hm,e.field] with p hp h
  simp only [Pi.sub_apply,Pi.add_apply,Real.inner_apply,h.1,h.2]
  have ht := point_bound s hp (a p) (b p) (g p) (k p)
  unfold density at ht
  linarith only [ht]

theorem residual_orth (n : ℕ) (w : H) : Perp n (w - proj n w) := by
  intro q hq
  rw [inner_sub_left,project hq,sub_self]

private theorem stage (s : Shape x y) (hw : Grad w g k) (hn : r+1 ≤ n) :
    rate (r+2)*‖proj n w - proj (r+1) w‖^2 ≤
    coeff x y * Q x y (g-proj r g) (k-proj r k) := by
  let f := proj n w - proj (r+1) w
  have hf : f ∈ P n := (P _).sub_mem (proj_mem _ _) (nested hn (proj_mem _ _))
  have he : Perp (r+1) f := by
    intro q hq
    unfold f
    rw [inner_sub_left,project (nested hn hq),project hq,sub_self]
  obtain ⟨a,b,U,D,L,e,hl,h⟩ := poly_gap hn hf he
  have hU := (e.columns he).1 _ (proj_mem r g)
  have hD := (e.columns he).2 _ (proj_mem r k)
  have hL := e.perp he _ (proj_mem (r+1) w)
  have ht := e.bound s (g-proj r g) (k-proj r k)
  rw [inner_sub_left,inner_sub_left,real_inner_comm U (proj r g),
    real_inner_comm D (proj r k),hU,hD,sub_zero,sub_zero,e.dual hw,e.dual e.grad] at ht
  have el : inner ℝ f L = inner ℝ w L := by
    unfold f
    rw [inner_sub_left,project hl,real_inner_comm L (proj (r+1) w),hL,sub_zero]
  rw [← el] at ht
  rw [← real_inner_self_eq_norm_sq]
  exact h.trans (by linarith only [ht])

private theorem best {p : H} (q : H) (hp : p ∈ P n) :
    ‖proj n q‖^2 ≥ 2*inner ℝ q p - ‖p‖^2 := by
  have h := real_inner_self_nonneg (x := proj n q-p)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (proj n q) p,project hp,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem tail (s : Shape x y) (hw : Grad w g k) (r : ℕ) :
    rate (r+2)*‖w-proj (r+1) w‖^2 ≤ coeff x y * Q x y (g-proj r g) (k-proj r k) := by
  let q := w-proj (r+1) w
  let B := coeff x y * Q x y (g-proj r g) (k-proj r k)
  have h : ∀ p : H, rate (r+2)*(2*inner ℝ q p - ‖p‖^2) ≤ B := by
    apply dense (s := {p | rate (r+2)*(2*inner ℝ q p - ‖p‖^2) ≤ B})
      (isClosed_le (by fun_prop) continuous_const)
    intro n p hp
    let N := max (r+1) n
    have hr : r+1 ≤ N := le_max_left _ _
    have he : proj N q = proj N w - proj (r+1) w := by
      unfold q
      rw [map_sub]
      exact congrArg (proj N w - ·) ((P N).starProjection_eq_self_iff.mpr
        (nested hr (proj_mem _ _)))
    have h₁ := mul_le_mul_of_nonneg_left (best q (nested (le_max_right (r+1) n) hp))
      (show 0 ≤ rate (r+2) by unfold rate; positivity)
    rw [he] at h₁
    exact h₁.trans (stage s hw hr)
  have e := h q
  rw [real_inner_self_eq_norm_sq,two_mul,add_sub_cancel_right] at e
  exact e

end TriangleSimplicity.Moments
