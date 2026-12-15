import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Extr

/-! Sequential Γ-convergence on varying feasible sets. -/
open Set Filter Topology
namespace ShapeAnalysis
variable {X : Type*} [TopologicalSpace X]

/-- Real-valued constrained energies. The two conditions apply to admissible
sequences. Feasibility of cluster points is a separate closedness question. -/
structure GammaConvergence (S : ℕ → Set X) (F : ℕ → X → ℝ) (K : Set X) (J : X → ℝ) : Prop where
  lower : ∀ x ∈ K, ∀ u : ℕ → X, (∀ n, u n ∈ S n) → Tendsto u atTop (𝓝 x) →
    ∀ a < J x, ∀ᶠ n in atTop, a < F n (u n)
  recovery : ∀ x ∈ K, ∃ u : ℕ → X, (∀ n, u n ∈ S n) ∧ Tendsto u atTop (𝓝 x) ∧
    Tendsto (fun n => F n (u n)) atTop (𝓝 (J x))

variable {S : ℕ → Set X} {F : ℕ → X → ℝ} {K : Set X} {J : X → ℝ}

/-- Limits of approximate optimizers minimize the limiting objective.
Their energies converge even if the optimizer is not unique. -/
theorem GammaConvergence.minimizers (h : GammaConvergence S F K J)
    {u : ℕ → X} {x : X} {ε : ℕ → ℝ} (hu : ∀ n, u n ∈ S n)
    (hmin : ∀ n, ∀ y ∈ S n, F n (u n) ≤ F n y + ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hx : x ∈ K) (ht : Tendsto u atTop (𝓝 x)) :
    IsMinOn J K x ∧ Tendsto (fun n => F n (u n)) atTop (𝓝 (J x)) := by
  have hi (y) (hy : y ∈ K) (b : ℝ) (hb : J y < b) :
      ∀ᶠ n in atTop, F n (u n) < b := by
    obtain ⟨v,hv,_,he⟩ := h.recovery y hy
    have he' := he.add hε
    rw [add_zero] at he'
    exact (he'.eventually (gt_mem_nhds hb)).mono
      (fun n hn => lt_of_le_of_lt (hmin n _ (hv n)) hn)
  have hl := h.lower x hx u hu ht
  refine ⟨isMinOn_iff.mpr ?_,tendsto_order.mpr ⟨hl,hi x hx⟩⟩
  intro y hy
  by_contra! hn
  obtain ⟨a,ha,hb⟩ := exists_between hn
  obtain ⟨n,hn₁,hn₂⟩ := ((hi y hy a ha).and (hl a hb)).exists
  exact hn₁.not_ge hn₂.le

end ShapeAnalysis
