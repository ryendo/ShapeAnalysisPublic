import ShapeAnalysis.Numerics.FEM.P1Convergence
import ShapeAnalysis.Numerics.FEM.RitzSpectrum

/-! Convergence of the actual ordered P1 spectrum on a triangle. -/
noncomputable section
open Set Filter Topology SpectralGeometry
open ShapeAnalysis.FEM.Lattice ShapeAnalysis.Verified
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

/-- A single mesh threshold works for every represented rank. -/
theorem reciprocal_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ n, ∀ E : Numbering d n, E.Full → ∀ i : Fin n,
      (SpecGeo.level F.dom (ordinal i))⁻¹ - ((F.p1Pencil E).values i)⁻¹ ∈ Icc 0 ε := by
  filter_upwards [F.p1_error_eventually (Real.sqrt_pos.mpr he)] with d h n E hE i
  simpa only [Real.sq_sqrt he.le] using (F.p1 E).reciprocal_error (h n E hE) i

/-- Only valid finite indices occur. Mesh depths may skip levels, and
the numbering may change at each step. -/
theorem p1_value_tendsto (k : ℕ) {r n : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (E : ∀ j, Numbering (r j) (n j)) (hE : ∀ j, (E j).Full) (hk : ∀ j, k < n j) :
    Tendsto (fun j => (F.p1Pencil (E j)).values ⟨k,hk j⟩) atTop
      (𝓝 (SpecGeo.level F.dom ⟨k+1,Nat.succ_pos k⟩)) := by
  let levelK := SpecGeo.level F.dom ⟨k+1,Nat.succ_pos k⟩
  let μ := fun j => (F.p1Pencil (E j)).values ⟨k,hk j⟩
  have hi : Tendsto (fun j => (μ j)⁻¹) atTop (𝓝 levelK⁻¹) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hr.eventually (F.reciprocal_eventually (half_pos he))] with j h
    have hb : levelK⁻¹ - (μ j)⁻¹ ∈ Icc 0 (ε/2) := h _ _ (hE j) ⟨k,hk j⟩
    rw [dist_comm,Real.dist_eq,abs_of_nonneg hb.1]
    exact hb.2.trans_lt (half_lt_self he)
  have hp : 0 < levelK := SpecGeo.level_pos _ _
  simpa only [inv_inv] using hi.inv₀ (inv_ne_zero hp.ne')

theorem rank_available (k d : ℕ) : k < dofs (d+k+2) := by
  have h : k + 3 ≤ 2^(d+k+2) := by
    have : d+k+2 < 2^(d+k+2) := Nat.lt_two_pow_self
    omega
  unfold dofs
  have ha : (k+1)*2 ≤ (2^(d+k+2)-1)*(2^(d+k+2)-2) := by
    by_cases hk : k = 0
    · subst k
      simpa using Nat.mul_le_mul (show 2 ≤ 2^(d+0+2)-1 by omega)
        (show 1 ≤ 2^(d+0+2)-2 by omega)
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The canonical assembler converges at every fixed zero-based rank.
The offset only ensures that the first pencil has enough rows. -/
theorem enumerated_value_tendsto (k : ℕ) :
    Tendsto (fun d => (F.p1Pencil (enumerate (d+k+2))).values ⟨k,rank_available k d⟩)
      atTop (𝓝 (SpecGeo.level F.dom ⟨k+1,Nat.succ_pos k⟩)) :=
  F.p1_value_tendsto k (r := fun d => d+k+2)
    (tendsto_atTop_mono (fun d => by dsimp; omega) tendsto_id)
    (fun d => enumerate (d+k+2)) (fun _ => enumerate_full _) (rank_available k)

end ShapeAnalysis.FEM.Frame
