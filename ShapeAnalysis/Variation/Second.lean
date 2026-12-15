import ShapeAnalysis.Variation.Eigenbranch
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Material derivatives, cluster splitting and the second variation on a reference space. -/
open Filter Topology Set
noncomputable section
namespace ShapeAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ}

/-- The total derivative along a deformation separates into material transport
and the derivative at fixed spatial position. -/
theorem material_derivative {f : ℝ × E → F} {T : ℝ → E} {v : E}
    {D : (ℝ × E) →L[ℝ] F} (hf : HasFDerivAt f D (x, T x)) (hv : HasDerivAt T v x) :
    HasDerivAt (fun t => f (t, T t)) (D (1, 0) + D (0, v)) x := by
  rw [← map_add]
  have hp : HasDerivAt (fun t => (t,T t)) (1,v) x := HasDerivAt.prodMk (hasDerivAt_id' x) hv
  simpa [Function.comp_def] using hf.comp_hasDerivAt x hp

variable {A M A₁ M₁ : ℝ → Form E} {A₂ M₂ : Form E}
  {u : ℝ → E} {w : E} {μ : ℝ → ℝ}

/-- On a multiple eigenspace every differentiable branch solves the restricted
first-order pencil, with the same derivative against every left eigenvector. -/
theorem splitting_equation (ha : HasDerivAt A (A₁ x) x) (hm : HasDerivAt M (M₁ x) x)
    (hu : HasDerivAt u w x) (hμ : DifferentiableAt ℝ μ x)
    (eqn : ∀ᶠ t in 𝓝 x, ∀ v, A t (u t) v = μ t * M t (u t) v)
    {v : E} (left : ∀ z, A x z v = μ x * M x z v) :
    A₁ x (u x) v - μ x * M₁ x (u x) v = deriv μ x * M x (u x) v := by
  have hv := hasDerivAt_const x v
  have h := ((ha.clm_apply hu).clm_apply hv).unique
    ((hμ.hasDerivAt.mul ((hm.clm_apply hu).clm_apply hv)).congr_of_eventuallyEq
      (eqn.mono (fun _ e => e v)))
  simp only [map_zero, add_zero, add_apply, left] at h
  linarith

/-- Derivative of a moving form evaluated on a moving vector. -/
def formRate (B C : Form E) (z v : E) := C z z + B v z + B z v

theorem formRate_spec (ha : HasDerivAt A A₂ x) (hu : HasDerivAt u w x) :
    HasDerivAt (fun t => A t (u t) (u t)) (formRate (A x) A₂ (u x) w) x :=
  (ha.clm_apply hu).clm_apply hu

/-- No derivative of the eigenvector of order two is required. -/
theorem eigenbranch_second (ha : ∀ᶠ t in 𝓝 x, HasDerivAt A (A₁ t) t)
    (hm : ∀ᶠ t in 𝓝 x, HasDerivAt M (M₁ t) t)
    (ha₂ : HasDerivAt A₁ A₂ x) (hm₂ : HasDerivAt M₁ M₂ x)
    (hu : HasDerivAt u w x) (hc : ∀ᶠ t in 𝓝 x, ContinuousAt u t)
    (unit : ∀ᶠ t in 𝓝 x, M t (u t) (u t) = 1)
    (left : ∀ᶠ t in 𝓝 x, ∀ v, A t v (u t) = μ t * M t v (u t))
    (right : ∀ᶠ t in 𝓝 x, ∀ v, A t (u t) v = μ t * M t (u t) v) :
    HasDerivAt (deriv μ)
      (formRate (A₁ x) A₂ (u x) w -
       (deriv μ x * M₁ x (u x) (u x) + μ x * formRate (M₁ x) M₂ (u x) w)) x := by
  have h : ∀ᶠ t in 𝓝 x, HasDerivAt μ
      (A₁ t (u t) (u t) - μ t * M₁ t (u t) (u t)) t := by
    filter_upwards [ha, hm, hc, unit, left, eventually_eventually_nhds.mpr right]
      with t a m c e l r using eigenbranch_hasDerivAt a m c e l r
  exact ((formRate_spec ha₂ hu).sub (h.self_of_nhds.differentiableAt.hasDerivAt.mul
    (formRate_spec hm₂ hu))).congr_of_eventuallyEq (h.mono (fun _ e => e.deriv))

/-- On a volume-preserving path the multiplier term contributes zero. -/
theorem constrained_second {J V : ℝ → ℝ} {c b : ℝ}
    (fixed : ∀ᶠ t in 𝓝 x, V t = V x)
    (hl : HasDerivAt (deriv (fun t => J t - c * V t)) b x) :
    HasDerivAt (deriv J) b x := by
  apply hl.congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr fixed] with t ht
  have he : (fun s => J s - c * V s) =ᶠ[𝓝 t] (fun s => J s - c * V x) :=
    ht.mono (fun _ e => by dsimp; rw [e])
  rw [he.deriv_eq, deriv_sub_const]

/-- A uniform derivative enclosure also encloses every finite difference quotient. -/
theorem secant_enclosure {a b l r : ℝ} (hab : a < b) (hc : ContinuousOn μ (Icc a b))
    (hd : DifferentiableOn ℝ μ (Ioo a b))
    (h : ∀ t ∈ Ioo a b, deriv μ t ∈ Icc l r) :
    (μ b - μ a) / (b - a) ∈ Icc l r := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope μ hab hc hd
  rw [← he]
  exact h t ht

end ShapeAnalysis
