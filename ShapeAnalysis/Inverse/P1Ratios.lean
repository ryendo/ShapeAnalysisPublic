import ShapeAnalysis.Inverse.Inverse
import ShapeAnalysis.Numerics.FEM.P1Spectrum
import ShapeAnalysis.Numerics.FEM.P1Bounds

/-! Consistency of ratio observations and recovery on finite candidate sets. -/
noncomputable section
open Filter Topology Set SpectralGeometry ShapeAnalysis.FEM.Lattice
namespace ShapeAnalysis.Triangle

theorem p1_three_rows (d : ℕ) : 2 < dofs (d+2) := by
  have h : 4 ≤ 2^(d+2) := by
    rw [pow_add]
    have hp : 0 < (2:ℕ)^d := by positivity
    omega
  have ha := Nat.mul_le_mul (show 3 ≤ 2^(d+2)-1 by omega) (show 2 ≤ 2^(d+2)-2 by omega)
  unfold dofs
  omega

/-- The first three ranks are present from depth two onwards. -/
def p1Triple (T : Triangle) (d : ℕ) (i : Fin 3) : ℝ :=
  (T.frame.p1Pencil (enumerate (d+2))).values ⟨i.val,by have := p1_three_rows d; omega⟩

def p1Ratios (T : Triangle) (d : ℕ) : ℝ × ℝ :=
  (T.p1Triple d 1 / T.p1Triple d 0,T.p1Triple d 2 / T.p1Triple d 0)

theorem p1Triple_tendsto (T : Triangle) (i : Fin 3) :
    Tendsto (fun d => T.p1Triple d i) atTop (𝓝 (T.eigenvalue (Verified.ordinal i))) :=
  T.frame.p1_value_tendsto i.val (r := fun d => d+2)
    (tendsto_atTop_mono (fun d => by dsimp; omega) tendsto_id)
    (fun d => enumerate (d+2)) (fun _ => enumerate_full _)
    (fun d => by have := p1_three_rows d; omega)

theorem p1Ratios_tendsto (T : Triangle) :
    Tendsto T.p1Ratios atTop (𝓝 T.ratios) := by
  have hp : T.eigenvalue (Verified.ordinal (0 : Fin 3)) ≠ 0 := (T.eigenvalue_pos _).ne'
  exact ((T.p1Triple_tendsto 1).div (T.p1Triple_tendsto 0) hp).prodMk_nhds
    ((T.p1Triple_tendsto 2).div (T.p1Triple_tendsto 0) hp)

/-- A positive limiting margin is essential. Separation by a nonzero
rounding or discretization error at one depth would not suffice. -/
theorem ratios_ne_iff (A B : Triangle) :
    A.ratios ≠ B.ratios ↔ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ d : ℕ in atTop, ε ≤ dist (A.p1Ratios d) (B.p1Ratios d) := by
  have h := A.p1Ratios_tendsto.dist B.p1Ratios_tendsto
  constructor
  · intro hn
    have hp := dist_pos.mpr hn
    exact ⟨_,half_pos hp,(h.eventually (lt_mem_nhds (half_lt_self hp))).mono fun _ he => he.le⟩
  rintro ⟨ε,hε,he⟩
  exact dist_pos.mp (hε.trans_le (ge_of_tendsto h he))

/-- A reformulation of global rigidity. The margin and depth may depend
on the pair of normalized triangles. -/
theorem firstThree_iff_p1_separation :
    IdentifiesOn univ congruence firstThree ↔
      ∀ A ∈ unitFirst, ∀ B ∈ unitFirst, ¬congruence.r A B →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℕ in atTop, ε ≤ dist (A.p1Ratios d) (B.p1Ratios d) := by
  rw [firstThree_iff_ratios]
  constructor
  · intro h A ha B hb hn
    exact (ratios_ne_iff A B).mp (fun e => hn (h ha hb e))
  intro h A B ha hb he
  by_contra hn
  exact (ratios_ne_iff A B).mpr (h A ha B hb hn) he

/-- Consistency of approximate nearest fits with convergent observations
and vanishing optimization error. Only separation from the true candidate
is required. No injectivity assumption away from the candidate set enters. -/
theorem finite_recovery {S : Set Triangle} (hS : S.Finite)
    {T : Triangle} (hT : T ∈ S)
    (hsep : ∀ U ∈ S, T.ratios = U.ratios → congruence.r T U)
    {b : ℕ → ℝ × ℝ} (hb : Tendsto b atTop (𝓝 T.ratios))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, ∀ U ∈ S,
      (∀ V ∈ S, dist (U.p1Ratios d) (b d) ≤ dist (V.p1Ratios d) (b d) + δ d) →
      congruence.r T U := by
  apply (eventually_all_finite hS).mpr
  intro U hu
  by_cases hc : congruence.r T U
  · exact Eventually.of_forall fun _ _ => hc
  have hp : 0 < dist U.ratios T.ratios :=
    dist_pos.mpr (fun e => hc (hsep U hu e.symm))
  have ht := (T.p1Ratios_tendsto.dist hb).add hδ
  rw [dist_self,zero_add] at ht
  filter_upwards [ht.eventually_lt (U.p1Ratios_tendsto.dist hb) hp] with d hd hfit
  exact (hd.not_ge (hfit T hT)).elim

/-- With a known separation margin γ, the same mesh threshold works for
every measurement in the closed noise ball of radius δ. -/
theorem finite_noisy_recovery {S : Set Triangle} (hS : S.Finite)
    {T : Triangle} (hT : T ∈ S) {γ δ ε : ℝ}
    (hsep : ∀ U ∈ S, ¬congruence.r T U → γ ≤ dist U.ratios T.ratios)
    (hgap : 2*δ + ε < γ) :
    ∀ᶠ d : ℕ in atTop, ∀ U ∈ S, ∀ b, dist b T.ratios ≤ δ →
      (∀ V ∈ S, dist (U.p1Ratios d) b ≤ dist (V.p1Ratios d) b + ε) →
      congruence.r T U := by
  apply (eventually_all_finite hS).mpr
  intro U hu
  by_cases hc : congruence.r T U
  · exact Eventually.of_forall fun _ _ _ _ => hc
  have ha := (T.p1Ratios_tendsto.dist (tendsto_const_nhds (x := T.ratios))).add_const (2*δ+ε)
  rw [dist_self,zero_add] at ha
  have hb := U.p1Ratios_tendsto.dist (tendsto_const_nhds (x := T.ratios))
  filter_upwards [ha.eventually_lt hb (hgap.trans_le (hsep U hu hc))] with d hd b hnoise hfit
  have h₁ := dist_triangle (U.p1Ratios d) b T.ratios
  have h₂ := dist_triangle (T.p1Ratios d) T.ratios b
  rw [dist_comm T.ratios b] at h₂
  exact (hd.not_ge (by linarith only [h₁,h₂,hnoise,hfit T hT])).elim

end ShapeAnalysis.Triangle
