import TriangleSimplicity.Quotient

/-! Uniform approximation of the quotient by the ground state and L² totality. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open ClosedDomain

def fn (r : Bool) (m n : ℕ) : C(X,ℝ) :=
  ⟨fun x => mode r m n x,(smooth_mode r m n).continuous.comp continuous_subtype_val⟩
def gen (r : Bool) : C(X,ℝ) :=
  ⟨fun x => part r (tr x),(part r).continuous.comp (tr_smooth.continuous.comp continuous_subtype_val)⟩

def space : Submodule ℝ C(X,ℝ) :=
  Submodule.span ℝ (range (fun i : Bool × ℕ × ℕ => fn i.1 i.2.1 i.2.2))
theorem basic (r m n) : fn r m n ∈ space := Submodule.subset_span ⟨(r,m,n),rfl⟩

def right (r : Bool) (m n : ℕ) :=
  fn r (m+2) (n+1) + fn r m (n+2) + fn r (m+1) n
def left (r : Bool) (m n : ℕ) :=
  fn r (m+1) (n+2) + fn r (m+2) n + fn r m (n+1)

theorem action (i r : Bool) (m n : ℕ) :
    gen i * fn r (m+1) (n+1) ∈ space := by
  have hr (s) : right s m n ∈ space :=
    space.add_mem (space.add_mem (basic _ _ _) (basic _ _ _)) (basic _ _ _)
  have hl (s) : left s m n ∈ space :=
    space.add_mem (space.add_mem (basic _ _ _) (basic _ _ _)) (basic _ _ _)
  have e : gen i * fn r (m+1) (n+1) = (1/2:ℝ) •
      (if i then (if r then left false m n - right false m n
       else right true m n - left true m n) else right r m n + left r m n) := by
    ext x
    have h₁ := congrArg Complex.re (shift x m n)
    have h₂ := congrArg Complex.im (shift x m n)
    have h₃ := congrArg Complex.re (shift' x m n)
    have h₄ := congrArg Complex.im (shift' x m n)
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.add_im] at h₁ h₂ h₃ h₄
    cases i <;> cases r <;> simp [fn,mode,gen,part,left,right] <;> linarith
  rw [e]
  apply space.smul_mem
  split
  · split
    · exact space.sub_mem (hl _) (hr _)
    · exact space.sub_mem (hr _) (hl _)
  exact space.add_mem (hr _) (hl _)

def multipliers : Subalgebra ℝ C(X,ℝ) where
  carrier := {g | ∀ f ∈ space, g*f ∈ space}
  mul_mem' ha hb f hf := by rw [mul_assoc]; exact ha _ (hb f hf)
  add_mem' ha hb f hf := by rw [add_mul]; exact space.add_mem (ha f hf) (hb f hf)
  algebraMap_mem' c f hf := by rw [← Algebra.smul_def]; exact space.smul_mem c hf

theorem stable (i) : gen i ∈ multipliers := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨r,m,n⟩,rfl⟩ := hx
    change gen i * fn r m n ∈ space
    match m,n with
    | 0,n =>
      rw [show fn r 0 n = 0 by ext; simp [fn,mode],mul_zero]
      exact space.zero_mem
    | m,0 =>
      rw [show fn r m 0 = 0 by ext; simp [fn,mode],mul_zero]
      exact space.zero_mem
    | m+1,n+1 => exact action i r m n
  | zero => rw [mul_zero]; exact space.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact space.add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact space.smul_mem _ hx

theorem separates : multipliers.SeparatesPoints := by
  intro x y h
  by_cases e : gen false x = gen false y
  · exact ⟨_,⟨_,stable true,rfl⟩,fun f => h (separate (Complex.ext e f))⟩
  exact ⟨_,⟨_,stable false,rfl⟩,e⟩

def vec (r m n) := toL2 Ω (fn r m n)

theorem total (v : EuclideanL2 Ω)
    (hv : ∀ r m n, inner ℝ v (vec r m n) = 0) : v = 0 := by
  have hs (g : C(X,ℝ)) (hg : g ∈ space) : inner ℝ v (toL2 Ω g) = 0 := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨r,m,n⟩,rfl⟩ := hx
      exact hv r m n
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,inner_add_right,hx,hy,add_zero]
    | smul c x _ hx => rw [map_smul,real_inner_smul_right,hx,mul_zero]
  have ht (g : C(X,ℝ)) : inner ℝ v (toL2 Ω (g * fn false 1 1)) = 0 := by
    have ha : g ∈ closure (multipliers : Set C(X,ℝ)) :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ separates g
    have hc : IsClosed {f : C(X,ℝ) | inner ℝ v (toL2 Ω (f * fn false 1 1)) = 0} :=
      isClosed_eq (continuous_const.inner
        ((toL2 Ω).continuous.comp (continuous_id.mul continuous_const))) continuous_const
    exact closure_minimal (fun f (hf : f ∈ multipliers) => hs _ (hf _ (basic false 1 1))) hc ha
  apply valTest_total Ω
  intro φ
  obtain ⟨g,hg⟩ := test_quotient bubble φ
  have he : toL2 Ω (g * fn false 1 1) = valTest Ω φ := by
    apply Lp.ext
    refine (agrees _ _ φ ?_).trans (valTest_ae _ φ).symm
    intro x
    change g x * (F 1 1 x).re = _
    rw [ground,Complex.ofReal_re]
    exact hg x
  rw [← he]
  exact ht g

end TriangleSimplicity.Equi
