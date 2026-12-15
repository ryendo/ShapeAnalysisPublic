import ShapeAnalysis.Applications.ReferenceTriangle.SineTotal
import ShapeAnalysis.Spectrum.ModeCount

/-! Multiplication by 2(cos u + cos v) relates coincident eigenvalues to
strictly lower frequencies. No simplicity hypothesis is used. -/
noncomputable section
open Set Real MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Sine

open ClosedDomain

theorem orth_energy {m n i j : ℕ} (h : m^2+n^2 ≠ i^2+j^2) :
    inner ℝ (vec m n) (vec i j) = 0 := by
  have hk : 0 < k := div_pos pi_pos (by norm_num)
  have he : frequency m n ≠ frequency i j := by
    unfold frequency
    exact fun e => h (Nat.cast_injective (mul_right_cancel₀ (pow_ne_zero 2 hk.ne') e))
  exact (SpecGeo.compactProblem domain).mass_orthogonal he (solution m n) (solution i j)

private theorem self_adjoint (m n i j : ℕ) :
    inner ℝ (toL2 domain (A * basisFn m n)) (vec i j) =
    inner ℝ (vec m n) (toL2 domain (A * basisFn i j)) := by
  let a := fun x => 2 * (cos (u x) + cos (v x))
  have e (p q : ℕ) : ⇑(toL2 domain (A * basisFn p q)) =ᵐ[domain.measure]
      fun x => a x * pair p q x := agrees _ _ _ fun _ => rfl
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e m n,e i j,value_ae m n,value_ae i j] with x h₁ h₂ h₃ h₄
  unfold vec
  rw [h₁,h₂,h₃,h₄,Real.inner_apply,Real.inner_apply]
  ring

/-- After shifting the first frequency up, only two downward shifts on
the right could have the original energy. -/
theorem shift_inner (a b c d : ℕ) (h : a ≠ b)
    (e : (a+2)^2+(b+1)^2 = (c+1)^2+(d+1)^2) :
    inner ℝ (vec (a+2) (b+1)) (vec (c+1) (d+1)) =
    inner ℝ (vec (a+1) (b+1)) (vec c (d+1)) +
    inner ℝ (vec (a+1) (b+1)) (vec (c+1) d) := by
  have eq := self_adjoint (a+1) (b+1) (c+1) (d+1)
  rw [shiftA,shiftA] at eq
  simp only [map_add,vector_eq,inner_add_left,inner_add_right] at eq
  ring_nf at e
  rw [orth_energy (m := a) (n := b+1) (i := c+1) (j := d+1) (by ring_nf; omega),
    orth_energy (m := a+1) (n := b+2) (i := c+1) (j := d+1) (by ring_nf; omega),
    orth_energy (m := a+1) (n := b) (i := c+1) (j := d+1) (by ring_nf; omega),
    orth_energy (m := a+1) (n := b+1) (i := c+2) (j := d+1) (by ring_nf; omega),
    orth_energy (m := a+1) (n := b+1) (i := c+1) (j := d+2) (by ring_nf; omega)] at eq
  simpa using eq

theorem norm_step (a b : ℕ) (h : a ≠ b) (h' : a+1 ≠ b) :
    ‖vec (a+2) (b+1)‖^2 = ‖vec (a+1) (b+1)‖^2 := by
  have e := shift_inner a b (a+1) b h rfl
  rw [orth_energy (m := a+1) (n := b+1) (i := a+2) (j := b) (by ring_nf; omega),
    add_zero,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  exact e

private theorem above (a b c d : ℕ) (hc : d < c) (ha : c+1 < a+2)
    (e : (a+2)^2+(b+1)^2 = (c+1)^2+(d+1)^2) :
    inner ℝ (vec (a+2) (b+1)) (vec (c+1) (d+1)) = 0 := by
  have h : a ≠ b := by
    intro h
    have hu := Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0)
    have hv := Nat.pow_le_pow_left (show d+1 ≤ b+1 by omega) 2
    omega
  rw [shift_inner a b c d h e]
  ring_nf at e
  rw [orth_energy (m := a+1) (n := b+1) (i := c) (j := d+1) (by ring_nf; omega),
    orth_energy (m := a+1) (n := b+1) (i := c+1) (j := d) (by ring_nf; omega),add_zero]

private theorem above_of_lt {m n i j : ℕ} (hn : 0 < n) (hj : 0 < j)
    (hi : j < i) (h : i < m) (e : m^2+n^2 = i^2+j^2) : inner ℝ (vec m n) (vec i j) = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [Nat.add_comm 2 a,Nat.add_comm 1 b,Nat.add_comm 1 c,Nat.add_comm 1 d] at e ⊢
  exact above a b c d (by omega) (by omega) e

/-- Orthogonality includes distinct pairs with the same sum of squares. -/
theorem orthogonal {m n i j : ℕ} (hn : 0 < n) (hm : n < m)
    (hj : 0 < j) (hi : j < i) (hne : (m,n) ≠ (i,j)) : inner ℝ (vec m n) (vec i j) = 0 := by
  by_cases e : m^2+n^2 = i^2+j^2
  · rcases lt_trichotomy m i with h|rfl|h
    · rw [real_inner_comm]
      exact above_of_lt hj hn hm h e.symm
    · exact (hne (Prod.ext rfl ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
        (Nat.add_left_cancel e)))).elim
    exact above_of_lt hn hj hi h e
  exact orth_energy e

private theorem first_row (m : ℕ) : ‖vec (m+2) 1‖^2 = ‖vec 2 1‖^2 := by
  induction m with
  | zero => rfl
  | succ m ih => exact (norm_step (m+1) 0 (by omega) (by omega)).trans ih

theorem common_norm {m n : ℕ} (hn : 0 < n) (hm : n < m) :
    ‖vec m n‖^2 = ‖vec 2 1‖^2 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
    rw [Nat.add_comm 2 a] at hm ⊢
    clear hn
    induction n with
    | zero => exact first_row a
    | succ n ih =>
      have e := norm_step n (a+1) (by omega) (by omega)
      rw [swap (a+2) (n+2),norm_neg,swap (a+2) (n+1),norm_neg] at e
      exact e.trans (ih (by omega))

theorem vec_ne {m n : ℕ} (hn : 0 < n) (hm : n < m) : vec m n ≠ 0 := by
  intro h
  have e := common_norm hn hm
  rw [h,norm_zero,zero_pow (by decide)] at e
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ground_ne)).ne e

end ShapeAnalysis.FEM.Reference.Sine
