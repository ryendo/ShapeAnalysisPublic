import ShapeAnalysis.Optimization.Problem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Local arguments for cells that interval separation cannot resolve. -/
open Set Filter Topology
namespace ShapeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- On a star-convex parameter cell it suffices to control the outward
directional derivative away from the proposed optimum. -/
theorem minimize_of_radial {J : E → ℝ} {G : E → E →L[ℝ] ℝ} {a : E}
    (ha : a ∈ S) (hs : StarConvex ℝ a S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt J (G x) S x)
    (hp : ∀ x ∈ S, x ≠ a → 0 < G x (x - a)) :
    MinimizesUpTo S (Setoid.ker id) J a := by
  refine minimizesUpTo_of_strict ha (fun _ _ _ _ he => congrArg J he) ?_
  intro x hx hne
  change x ≠ a at hne
  let p := fun t : ℝ => a + t • (x - a)
  have hm : MapsTo p (Icc 0 1) S := fun _ ht => hs.add_smul_sub_mem hx ht.1 ht.2
  have ht (t : ℝ) : HasDerivAt p (x - a) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (x-a)).const_add a)
  have hc : ContinuousOn (J ∘ p) (Icc 0 1) :=
    (show ContinuousOn J S from fun y hy => (hd y hy).continuousWithinAt).comp
      (fun t _ => (ht t).continuousAt.continuousWithinAt) hm
  have hd' (t : ℝ) (ht' : t ∈ Ioo 0 1) :
      HasDerivAt (J ∘ p) (G (p t) (x - a)) t :=
    (hd _ (hm (Ioo_subset_Icc_self ht'))).comp_hasDerivAt t (ht t)
      (Filter.eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) fun _ hy => hm hy)
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope (J ∘ p) (fun t => G (p t) (x-a))
    zero_lt_one hc hd'
  have hca : p c ≠ a := by
    intro h0
    have h1 : c • (x - a) = 0 := add_left_cancel (h0.trans (add_zero a).symm)
    exact (smul_ne_zero hc'.1.ne' (sub_ne_zero.mpr hne)) h1
  have h := hp (p c) (hm (Ioo_subset_Icc_self hc')) hca
  have he' : p c - a = c • (x - a) := add_sub_cancel_left _ _
  rw [he', map_smul, smul_eq_mul, he] at h
  simpa [p] using (pos_of_mul_pos_right h hc'.1.le)

end ShapeAnalysis
