import Intval2Lean.Positivity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Certifying an equilibrium with a uniform matrix interval for the Hessian.
The same estimate quantifies the effect of a force error at any proposed geometry. -/

noncomputable section
open Intval2Lean Matrix Set Metric
open scoped RealInnerProductSpace
namespace ShapeAnalysis.Schrodinger

abbrev Chart (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {V : Chart n → ℝ} {g : Chart n → Chart n} {s : Set (Chart n)}

/-- The interval encloses Hessian minus the claimed curvature margin.
The directional derivative is of the actual gradient along a line. -/
structure Curvature (g : Chart n → Chart n) (s : Set (Chart n)) (m : ℝ) where
  positive : 0 < m
  boxes : Boxes n n
  factor : Rats n n
  pivots : Fin n → ℚ
  check : Quad.LDLCheck boxes factor pivots
  H : Chart n → Reals n n
  encl : ∀ x ∈ s, Encloses boxes (H x - m • (1 : Reals n n))
  symm : ∀ x ∈ s, (H x).IsHermitian
  deriv : ∀ x d : Chart n, ∀ t : ℝ, x + t • d ∈ s →
    HasDerivAt (fun r : ℝ => ⟪g (x + r • d), d⟫)
      (WithLp.ofLp d ⬝ᵥ (H (x + t • d)).mulVec (WithLp.ofLp d)) t

variable {m : ℝ} (C : Curvature g s m)
include C

theorem Curvature.coercive {x : Chart n} (hx : x ∈ s) (d : Chart n) :
    m * ‖d‖^2 ≤ WithLp.ofLp d ⬝ᵥ (C.H x).mulVec (WithLp.ofLp d) := by
  have he : (C.H x - m • (1 : Reals n n)).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,(C.symm x hx).eq]
    simp
  have h := (Quad.ldl_psd C.factor C.pivots C.check (C.encl x hx) he).dotProduct_mulVec_nonneg
    (WithLp.ofLp d)
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h ⊢
  exact sub_nonneg.mp h

theorem Curvature.monotone (hs : Convex ℝ s) {x y : Chart n} (hx : x ∈ s) (hy : y ∈ s) :
    m * ‖y-x‖^2 ≤ ⟪g y - g x, y-x⟫ := by
  let d := y-x
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • d ∈ s := by
    rw [show x + t • d = (1-t) • x + t • y by unfold d; rw [sub_smul, one_smul,smul_sub]; abel]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hp t ht := C.deriv x d t (hmem t ht)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
    (fun t ht => hp t (Ioo_subset_Icc_self ht))
  have ht := (C.coercive (hmem c (Ioo_subset_Icc_self hc)) d).trans_eq he
  rw [inner_sub_left]
  simpa [d] using ht

/-- Residual divided by curvature controls displacement, also at a
constrained minimum. In particular the estimate does not require a zero
of the gradient to have been located in advance. -/
theorem Curvature.location (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasFDerivAt V (innerSL ℝ (g x)) x)
    {x z : Chart n} (hx : x ∈ s) (hz : z ∈ s) (he : IsMinOn V s z) :
    dist z x ≤ ‖g x‖ / m := by
  have h0 : 0 ≤ ⟪g z,x-z⟫ := he.localize.hasFDerivWithinAt_nonneg
    (hd z hz).hasFDerivWithinAt (sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset hz hx))
  have ht := C.monotone hs hz hx
  rw [inner_sub_left] at ht
  have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (g x) (x-z))
  rw [dist_comm, dist_eq_norm, le_div_iff₀ C.positive]
  rcases (norm_nonneg (x-z)).eq_or_lt with hn | hn
  · rw [← hn,zero_mul]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hn
  linarith

theorem Curvature.uniqueMin (hs : Convex ℝ s) (hc : IsCompact s) (hne : s.Nonempty)
    (hd : ∀ x ∈ s, HasFDerivAt V (innerSL ℝ (g x)) x) :
    ∃ z ∈ s, IsMinOn V s z ∧ (∀ y ∈ s, V y ≤ V z → y = z) ∧
      ∀ x ∈ s, dist z x ≤ ‖g x‖ / m := by
  obtain ⟨z,hz,he⟩ := hc.exists_isMinOn hne (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  refine ⟨z,hz,he,?_,fun _ hx => C.location hs hd hx hz he⟩
  intro y hy h
  have hey : IsMinOn V s y := fun _ ha => h.trans (he ha)
  have h1 : 0 ≤ ⟪g z,y-z⟫ := he.localize.hasFDerivWithinAt_nonneg
    (hd z hz).hasFDerivWithinAt (sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset hz hy))
  have h2 : 0 ≤ ⟪g y,z-y⟫ := hey.localize.hasFDerivWithinAt_nonneg
    (hd y hy).hasFDerivWithinAt (sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset hy hz))
  rw [← neg_sub y z, inner_neg_right] at h2
  have hm := C.monotone hs hz hy
  rw [inner_sub_left] at hm
  by_contra hne'
  have hp := mul_pos C.positive (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne')))
  linarith

end ShapeAnalysis.Schrodinger
