import ShapeAnalysis.Applications.ReferenceTriangle.SineEquation
import ShapeAnalysis.Applications.ReferenceTriangle.SineAlgebra

/-! Completeness in the actual L² space of the triangular domain. -/
noncomputable section
open Set Real MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Sine

open ClosedDomain

def vec (m n : ℕ) := valueZero domain (state m n)

theorem vector_eq (m n : ℕ) : toL2 domain (basisFn m n) = vec m n :=
  Lp.ext ((agrees _ _ (pair m n) (fun _ => rfl)).trans (value_ae m n).symm)

theorem swap (m n : ℕ) : vec n m = -vec m n := by
  rw [← vector_eq,← vector_eq,← map_neg]
  congr 1
  ext
  simp [basisFn,pair]

@[simp] theorem diag (n : ℕ) : vec n n = 0 := by
  rw [← vector_eq, show basisFn n n = 0 by ext; simp [basisFn,pair],map_zero]

@[simp] theorem zero_right (n : ℕ) : vec n 0 = 0 := by
  rw [← vector_eq, show basisFn n 0 = 0 by ext; simp [basisFn,pair,wave],map_zero]

@[simp] theorem zero_left (n : ℕ) : vec 0 n = 0 := by rw [swap,zero_right,neg_zero]

theorem ground_ne : vec 2 1 ≠ 0 := by
  intro h
  have he : (fun _ : Plane => (0:ℝ)) =ᵐ[domain.measure] pair 2 1 := by
    have ht : ⇑(vec 2 1) =ᵐ[domain.measure] pair 2 1 := value_ae _ _
    rw [h] at ht
    exact (Lp.coeFn_zero ℝ 2 _).symm.trans ht
  have : (ae domain.measure).NeBot := ae_restrict_neBot.mpr
    (domain.carrier.isOpen.measure_pos volume domain.nonempty_carrier).ne'
  obtain ⟨x,hx,e⟩ := ((ae_inside domain).and he).exists
  rw [pair_ground,Pi.smul_apply,smul_eq_mul] at e
  exact (mul_pos (by norm_num : (0:ℝ) < 2) (pos x hx)).ne e

private theorem total_aux (w : EuclideanL2 domain)
    (h : ∀ m n, inner ℝ w (vec m n) = 0) : w = 0 := by
  have hs (g : C(X,ℝ)) (hg : g ∈ space) : inner ℝ w (toL2 domain g) = 0 := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨m,n⟩,rfl⟩ := hx
      exact (congrArg (inner ℝ w) (vector_eq m n)).trans (h m n)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,inner_add_right,hx,hy,add_zero]
    | smul c x _ hx => rw [map_smul,real_inner_smul_right,hx,mul_zero]
  have ht (g : C(X,ℝ)) : inner ℝ w (toL2 domain (g * basisFn 2 1)) = 0 := by
    have ha : g ∈ closure (multipliers : Set C(X,ℝ)) :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ separates g
    have hc : IsClosed {f : C(X,ℝ) | inner ℝ w (toL2 domain (f * basisFn 2 1)) = 0} :=
      isClosed_eq (continuous_const.inner
        ((toL2 domain).continuous.comp (continuous_id.mul continuous_const))) continuous_const
    exact closure_minimal (fun f (hf : f ∈ multipliers) => hs _ (hf _ (basic 2 1))) hc ha
  apply valTest_total domain
  intro φ
  obtain ⟨g,hg⟩ := test_quotient mode.toBubble φ
  have he : toL2 domain (g * basisFn 2 1) = (2:ℝ) • valTest domain φ := by
    apply Lp.ext
    refine (agrees _ _ (fun x => 2 * φ x) ?_).trans ?_
    · intro x
      change g x * pair 2 1 x = _
      rw [pair_ground,Pi.smul_apply,smul_eq_mul,mul_left_comm]
      exact congrArg (fun a : ℝ => 2 * a) (hg x)
    · refine Filter.EventuallyEq.symm ((Lp.coeFn_smul _ _).trans ?_)
      filter_upwards [valTest_ae _ φ] with x hx
      exact congrArg (fun a : ℝ => 2 * a) hx
  have e := ht g
  rw [he,real_inner_smul_right] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

/-- The modes with strictly ordered positive frequencies form a total family. -/
theorem total (w : EuclideanL2 domain)
    (h : ∀ m n, 0 < n → n < m → inner ℝ w (vec m n) = 0) : w = 0 := by
  apply total_aux w
  intro m n
  rcases lt_trichotomy n m with e|e|e
  · by_cases hn : n = 0
    · simp [hn]
    exact h m n (Nat.pos_of_ne_zero hn) e
  · simp [e]
  by_cases hm : m = 0
  · simp [hm]
  rw [swap,inner_neg_right,h n m (Nat.pos_of_ne_zero hm) e,neg_zero]

end ShapeAnalysis.FEM.Reference.Sine
