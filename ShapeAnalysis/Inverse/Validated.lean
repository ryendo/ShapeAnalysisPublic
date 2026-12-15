import ShapeAnalysis.Inverse.Stability
import Mathlib.Topology.MetricSpace.Contracting

/-! Validated reconstruction by a fixed preconditioner on a closed chart. -/
open Filter Metric Set
open scoped NNReal Topology
namespace ShapeAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {D : E → E →L[ℝ] F} {a : E} {r : ℝ}

/-- Both the true datum and the computed fit can have nonzero residual. -/
theorem reconstruction_error {s : Set E} (hs : Convex ℝ s) (B : F →L[ℝ] E)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    {q : ℝ} (hq : q < 1) (h : ∀ x ∈ s, ‖B.comp (D x) - ContinuousLinearMap.id ℝ E‖ ≤ q)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {b : F} {δ ε : ℝ}
    (hδ : dist (f x) b ≤ δ) (hε : dist (f y) b ≤ ε) :
    dist y x ≤ ‖B‖ * (δ + ε) / (1 - q) := by
  have ht := dist_triangle_right (f y) (f x) b
  rw [le_div_iff₀ (sub_pos.mpr hq), mul_comm, dist_eq_norm]
  refine (inverse_bound hs B hd h hx hy).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← dist_eq_norm]
  linarith

/-- A ball inclusion test and a uniform derivative test certify a unique
solution. Injectivity of the preconditioner rules out spurious fixed points. -/
theorem krawczyk_ball [CompleteSpace E] (B : F →L[ℝ] E) (hinj : Function.Injective B)
    (b : F) (hr : 0 ≤ r) {q : ℝ≥0} (hq : q < 1)
    (hd : ∀ x ∈ closedBall a r, HasFDerivWithinAt f (D x) (closedBall a r) x)
    (h : ∀ x ∈ closedBall a r, ‖B.comp (D x) - ContinuousLinearMap.id ℝ E‖ ≤ (q : ℝ))
    (res : ‖B (f a - b)‖ ≤ (1 - (q : ℝ)) * r) :
    ∃ z ∈ closedBall a r, f z = b ∧
      (∀ y ∈ closedBall a r, f y = b → y = z) ∧
      Tendsto (fun n : ℕ => (fun x => x - B (f x - b))^[n] a) atTop (𝓝 z) ∧
      ∀ n : ℕ, dist ((fun x => x - B (f x - b))^[n] a) z ≤ (q : ℝ)^n * r := by
  let s := closedBall a r
  let g := fun x => x - B (f x - b)
  have ha : a ∈ s := mem_closedBall_self hr
  have hc (x) (hx : x ∈ s) :
      HasFDerivWithinAt (B ∘ f) (B.comp (D x)) s x :=
    B.hasFDerivAt.comp_hasFDerivWithinAt x (hd x hx)
  have hl (x) (hx : x ∈ s) (y) (hy : y ∈ s) : dist (g x) (g y) ≤ (q : ℝ) * dist x y := by
    have ht := (convex_closedBall a r).norm_image_sub_le_of_norm_hasFDerivWithin_le' hc h hy hx
    change ‖B (f x) - B (f y) - (x - y)‖ ≤ _ at ht
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
    unfold g
    rw [map_sub, map_sub, show -(x - (B (f x) - B b) - (y - (B (f y) - B b))) =
        B (f x) - B (f y) - (x - y) by abel]
    exact ht
  have hm : MapsTo g s s := by
    intro x hx
    have hb : dist (g a) a ≤ (1 - (q : ℝ)) * r := by
      simpa [g, dist_eq_norm] using res
    apply mem_closedBall.mpr
    have he := (hl x hx a ha).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp hx) q.coe_nonneg)
    linarith [dist_triangle (g x) (g a) a]
  have hg : ContractingWith q (hm.restrict g s s) :=
    ⟨hq, LipschitzWith.of_dist_le_mul fun x y => hl x x.property y y.property⟩
  obtain ⟨z,hz,fix,ht,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hg ha (edist_ne_top _ _)
  have hf : g z = z := fix
  have he : f z = b := by
    apply sub_eq_zero.mp
    apply hinj
    rw [map_zero]
    exact sub_eq_self.mp hf
  refine ⟨z,hz,he,?_,ht,?_⟩
  · intro y hy ey
    exact identifiesOn_of_derivative (convex_closedBall a r) B hd
      (show (q : ℝ) < 1 by exact_mod_cast hq) h hy hz (ey.trans he.symm)
  · change ∀ n : ℕ, dist (g^[n] a) z ≤ (q : ℝ)^n * r
    intro n
    induction n with
    | zero => simpa [dist_comm] using mem_closedBall.mp hz
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hb := hl _ (hm.iterate n ha) _ hz
      rw [hf] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left ih q.coe_nonneg)

end ShapeAnalysis
