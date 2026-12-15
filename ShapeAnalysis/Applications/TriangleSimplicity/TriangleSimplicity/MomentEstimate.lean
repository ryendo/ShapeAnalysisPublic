import TriangleSimplicity.MomentWeak

/-! Lower bound using only the degree-ten moments of a weak state. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

variable {x y t : ℝ}

theorem form_eq (x y : ℝ) (f : State) : form x (x^2+y) f = Q x y (dir e0 f) (dir e1 f) := by
  let g := gradZero Ω f
  let a := dir e0 f
  let b := dir e1 f
  have ha := (L2.integrable_inner (𝕜 := ℝ) g g).const_mul (x^2+y-x+1)
  have hb := (L2.integrable_inner (𝕜 := ℝ) ((reflect 1 0).compLpL 2 Ω.measure g) g).const_mul
    (x^2+y-x-1/2)
  have hc := (L2.integrable_inner (𝕜 := ℝ) ((reflect 0 1).compLpL 2 Ω.measure g) g).const_mul
    (2*h*(x-1/2))
  have he := (L2.integrable_inner (𝕜 := ℝ) a a).const_mul (x^2+y)
  have hd := (L2.integrable_inner (𝕜 := ℝ) a b).const_mul (2*x)
  have hf := L2.integrable_inner (𝕜 := ℝ) b b
  unfold form Q energy bend
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),← real_inner_self_eq_norm_sq]
  simp only [L2.inner_def]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_sub he hd,← integral_add ha hb]
  have hl := integral_sub (ha.add hb) hc
  have hr := integral_add (he.sub hd) hf
  simp only [Pi.add_apply,Pi.sub_apply] at hl hr
  rw [← hl,← hr,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(reflect 1 0).coeFn_compLpL g,(reflect 0 1).coeFn_compLpL g,
    dir_ae e0 f,dir_ae e1 f] with p h₁ h₂ h₃ h₄
  unfold g at h₁ h₂
  rw [h₁,h₂,h₃,h₄,shear_eq,shear_eq,real_inner_self_eq_norm_sq,norm_plane]
  simp [g,e0,e1,inner_add_right,real_inner_smul_right,axis,EuclideanSpace.inner_single_right,
    shear]
  ring_nf
  rw [hsq]
  ring

theorem Q_nonneg (s : Shape x y) (g k : H) : 0 ≤ Q x y g k := by
  have h := real_inner_self_nonneg (x := k-x • g)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_comm g k] at h
  unfold Q
  linarith only [h,mul_nonneg s.pos.le (real_inner_self_nonneg (x := g))]

theorem Q_split (x y : ℝ) (g k : H) (n : ℕ) :
    Q x y (g-proj n g) (k-proj n k) = Q x y g k - Q x y (proj n g) (proj n k) := by
  have aux (a b : H) : inner ℝ (a-proj n a) (b-proj n b) =
      inner ℝ a b - inner ℝ (proj n a) (proj n b) := by
    rw [inner_sub_right,residual_orth n _ _ (proj_mem n b),sub_zero,inner_sub_left]
    congr 1
    rw [real_inner_comm b (proj n a),real_inner_comm (proj n b) (proj n a),project (proj_mem _ _)]
  simp only [Q,aux]
  ring

theorem pyth (g : H) (n : ℕ) :
    ‖g-proj n g‖^2 = ‖g‖^2 - ‖proj n g‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_right,residual_orth n _ _ (proj_mem _ _),
    sub_zero,inner_sub_left,real_inner_comm g (proj n g),← project (proj_mem n g) g,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

def observed (n : ℕ) (x y : ℝ) (f : State) :=
  Q x y (proj n (dir e0 f)) (proj n (dir e1 f))

def mix (x y t : ℝ) := t*coeff x y/143

theorem lower (s : Shape x y) (ht : 0 ≤ t) (hu : mix x y t ≤ 1) (f : State) :
    mix x y t * observed 9 x y f + (1-mix x y t)*observed 11 x y f -
      t*‖proj 10 (valueZero Ω f)‖^2 ≤ form x (x^2+y) f - t*mass f := by
  have a := tail s (grad f) 9
  rw [Q_split,pyth,show rate (9+2) = 143 by norm_num [rate]] at a
  have b := Q_nonneg s (dir e0 f-proj 11 (dir e0 f)) (dir e1 f-proj 11 (dir e1 f))
  rw [Q_split] at b
  have d := mul_nonneg (sub_nonneg.mpr hu) b
  unfold mix at d ⊢
  rw [form_eq]
  unfold observed mass
  linarith only [d,mul_le_mul_of_nonneg_left a ht]

end TriangleSimplicity.Moments
