import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Mosco convergence of closed energy spaces in a fixed real Hilbert space. -/
open Filter Set Topology
namespace ShapeAnalysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (U : ℕ → Submodule ℝ E) (V : Submodule ℝ E)

/-- Strong recovery and weak closure along every subsequence. -/
structure Mosco : Prop where
  recovery : ∀ x ∈ V, ∃ y : ℕ → E, (∀ n, y n ∈ U n) ∧ Tendsto y atTop (𝓝 x)
  weak : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (y : ℕ → E) (x : E),
    (∀ n, y n ∈ U (φ n)) →
    (∀ v, Tendsto (fun n => inner ℝ (y n) v) atTop (𝓝 (inner ℝ x v))) → x ∈ V

variable [∀ n, (U n).HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- In the energy metric the solution of the restricted linear problem
with Riesz datum f is the orthogonal projection of f. -/
def ResolventConvergence : Prop := ∀ f : E,
  Tendsto (fun n => (U n).starProjection f) atTop (𝓝 (V.starProjection f))

theorem mosco_of_resolvent (h : ResolventConvergence U V) : Mosco U V := by
  constructor
  · intro x hx
    exact ⟨_,fun n => (U n).starProjection_apply_mem x,
      by simpa only [Submodule.starProjection_eq_self_iff.mpr hx] using h x⟩
  intro φ hφ y x hy hw
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun n => InnerProductSpace.toDual ℝ E (y n))
    (fun v => by
      obtain ⟨c,hc⟩ := (hw v).norm.bddAbove_range
      exact ⟨c,fun i => hc ⟨i,rfl⟩⟩)
  rw [← V.orthogonal_orthogonal]
  apply (V.orthogonal.mem_orthogonal _).mpr
  intro v hv
  have h0 : V.starProjection v = 0 := by
    change v ∈ V.starProjection.ker
    rw [V.ker_starProjection]
    exact hv
  have ht := (h v).comp hφ.tendsto_atTop
  rw [h0] at ht
  have hb : Tendsto (fun n => inner ℝ (y n) v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun n => C * ‖(U (φ n)).starProjection v‖) ?_
      (by simpa [Function.comp_def] using ht.norm.const_mul C)
    intro n
    have hn := hC n
    rw [LinearIsometryEquiv.norm_map] at hn
    have hi : inner ℝ (y n) ((U (φ n)).starProjection v) = inner ℝ (y n) v := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (hy n)]
    rw [← hi, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [real_inner_comm]
  exact tendsto_nhds_unique (hw v) hb

theorem mosco_exhaustion (h : Monotone U) :
    Mosco U (⨆ n, U n).topologicalClosure :=
  mosco_of_resolvent _ _ (Submodule.starProjection_tendsto_closure_iSup U h)

end ShapeAnalysis
