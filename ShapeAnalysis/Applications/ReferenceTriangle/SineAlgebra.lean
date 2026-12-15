import ShapeAnalysis.Applications.ReferenceTriangle.SinePairs
import ShapeAnalysis.Analysis.ContinuousData

/-! The span of the modes is stable under the two elementary symmetric
functions of the cosines. They separate points of the closed triangle. -/
noncomputable section
open Set Real MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Sine

abbrev X := ClosedDomain.Points domain

def basisFn (m n : ℕ) : C(X,ℝ) :=
  ⟨fun x => pair m n x, (smooth_pair m n).continuous.comp continuous_subtype_val⟩

def A : C(X,ℝ) := ⟨fun x => 2*(cos (u x)+cos (v x)),continuous_const.mul
  ((continuous_cos.comp (smooth_u.continuous.comp continuous_subtype_val)).add
    (continuous_cos.comp (smooth_v.continuous.comp continuous_subtype_val)))⟩

def B : C(X,ℝ) := ⟨fun x => 4*cos (u x)*cos (v x),
  (continuous_const.mul (continuous_cos.comp (smooth_u.continuous.comp continuous_subtype_val))).mul
    (continuous_cos.comp (smooth_v.continuous.comp continuous_subtype_val))⟩

private theorem ordered {a b c d : ℝ} (hab : b ≤ a) (hcd : d ≤ c)
    (e : 2*(a+b) = 2*(c+d)) (f : 4*a*b = 4*c*d) : a = c ∧ b = d := by
  have h : (a-b)^2 = (c-d)^2 := by
    linear_combination ((a+b+c+d)/2)*e - f
  have g := (sq_eq_sq₀ (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)).mp h
  constructor <;> linarith

theorem separate {x y : X} (ha : A x = A y) (hb : B x = B y) : x = y := by
  obtain ⟨h₁,h₂,h₃⟩ := chamber x.property
  obtain ⟨g₁,g₂,g₃⟩ := chamber y.property
  have xu : u x ∈ Icc 0 π := ⟨h₁,h₂.trans h₃⟩
  have xv : v x ∈ Icc 0 π := ⟨h₁.trans h₂,h₃⟩
  have yu : u y ∈ Icc 0 π := ⟨g₁,g₂.trans g₃⟩
  have yv : v y ∈ Icc 0 π := ⟨g₁.trans g₂,g₃⟩
  obtain ⟨hu,hv⟩ := ordered (strictAntiOn_cos.antitoneOn xu xv h₂)
    (strictAntiOn_cos.antitoneOn yu yv g₂) ha hb
  have e := strictAntiOn_cos.injOn xu yu hu
  have f := strictAntiOn_cos.injOn xv yv hv
  have hk : k ≠ 0 := ne_of_gt (div_pos pi_pos (by norm_num))
  have a := mul_left_cancel₀ hk (show k * side 0 x = k * side 0 y from e)
  have b := mul_left_cancel₀ hk (show k * side 1 x = k * side 1 y from sub_right_injective f)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact add_left_cancel a
  · exact add_left_cancel b

def space : Submodule ℝ C(X,ℝ) :=
  Submodule.span ℝ (Set.range (fun j : ℕ × ℕ => basisFn j.1 j.2))

theorem basic (m n : ℕ) : basisFn m n ∈ space :=
  Submodule.subset_span ⟨(m,n),rfl⟩

theorem shiftA (m n : ℕ) :
    A * basisFn (m+1) (n+1) = basisFn (m+2) (n+1) + basisFn m (n+1) +
      basisFn (m+1) (n+2) + basisFn (m+1) n := by
  ext x
  simp only [A,basisFn,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.coe_mk,pair,wave_step]
  ring

private theorem shiftB (m n : ℕ) :
    B * basisFn (m+1) (n+1) = basisFn (m+2) (n+2) + basisFn m (n+2) +
      basisFn (m+2) n + basisFn m n := by
  ext x
  simp only [B,basisFn,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.coe_mk,pair,wave_step]
  ring

private theorem stable (g : C(X,ℝ))
    (h : ∀ m n, g * basisFn (m+1) (n+1) ∈ space) :
    ∀ f ∈ space, g*f ∈ space := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m,n⟩,rfl⟩ := hx
    change g * basisFn m n ∈ space
    have z : ∀ i j, i = 0 ∨ j = 0 → basisFn i j = 0 := by
      intro i j e
      rcases e with rfl|rfl <;> ext <;> simp [basisFn,pair,wave]
    cases m with
    | zero => rw [z _ _ (.inl rfl),mul_zero]; exact space.zero_mem
    | succ m =>
      cases n with
      | zero => rw [z _ _ (.inr rfl),mul_zero]; exact space.zero_mem
      | succ n => exact h m n
  | zero => rw [mul_zero]; exact space.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact space.add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact space.smul_mem _ hx

def multipliers : Subalgebra ℝ C(X,ℝ) where
  carrier := {g | ∀ f ∈ space, g*f ∈ space}
  mul_mem' ha hb f hf := by rw [mul_assoc]; exact ha _ (hb f hf)
  add_mem' ha hb f hf := by rw [add_mul]; exact space.add_mem (ha f hf) (hb f hf)
  algebraMap_mem' c f hf := by rw [← Algebra.smul_def]; exact space.smul_mem c hf

theorem separates : multipliers.SeparatesPoints := by
  have ha : A ∈ multipliers := stable A fun m n => by
    rw [shiftA]
    repeat' first | apply space.add_mem | apply basic
  have hb : B ∈ multipliers := stable B fun m n => by
    rw [shiftB]
    repeat' first | apply space.add_mem | apply basic
  intro x y h
  by_cases e : A x = A y
  · exact ⟨_,⟨B,hb,rfl⟩, fun f => h (separate e f)⟩
  exact ⟨_,⟨A,ha,rfl⟩,e⟩

end ShapeAnalysis.FEM.Reference.Sine
