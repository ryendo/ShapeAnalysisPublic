import ShapeAnalysis.Numerics.FEM.P1Nodes

/-! Local restrictions of the global functions, including the flipped child. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)
open ShapeAnalysis.FEM.Lattice
variable {d : ℕ} {q : Label}

theorem leaf_gap (d : ℕ) (j : Fin (4^d)) (q : Label) (i) (x) :
    F.gap d q i x = (F.leaf d j).gap 0 (localLabel d j q) i x := by
  induction d generalizing F q with
  | zero => rfl
  | succ d ih =>
    rw [leaf,localLabel,← ih]
    generalize address d j = a
    rcases a with ⟨_|k,l⟩
    · simp only [quarter,gap,child,central_weight,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
      rw [← abs_neg ((2:ℝ)^(d+1) * _ - _)]
      congr 1
      ring
    · simp only [quarter,gap,child,corner_weight,Int.cast_sub,Int.cast_ite,Int.cast_pow,
        Int.cast_ofNat,Int.cast_zero]
      congr 1
      split_ifs <;> ring

theorem leaf_roof (d : ℕ) (j : Fin (4^d)) (q : Label) (x) :
    (F.roof d q).f x = ((F.leaf d j).roof 0 (localLabel d j q)).f x := by
  simp only [roof_eq,F.leaf_gap d j q]

private theorem pair_sum {x : Plane} (hx : x ∈ Triangle.region F.triangle)
    {i j} (h : i ≠ j) : F.weight i x + F.weight j x ≤ 1 := by
  have hw := F.mem_region.mp hx
  have ht := F.total x
  rw [Fin.sum_univ_three] at ht
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith [hw 0,hw 1,hw 2]

theorem weight_le_one {x : Plane} (hx : x ∈ Triangle.region F.triangle) (i) :
    F.weight i x ≤ 1 := by
  have hw := F.mem_region.mp hx
  have ht := F.total x
  rw [Fin.sum_univ_three] at ht
  fin_cases i <;> simp <;> linarith [hw 0,hw 1,hw 2]

private theorem unit_hat (i : Fin 3) {x : Plane} (hx : x ∈ Triangle.region F.triangle) :
    (F.roof 0 (unit i)).hat x = F.weight i x := by
  have h : 1 - F.gap 0 (unit i) i x = F.weight i x := by
    simp only [gap,pow_zero,one_mul,unit,if_pos,Int.cast_one,
      abs_of_nonpos (sub_nonpos.mpr (F.weight_le_one hx i))]
    ring
  rw [Roof.hat]
  refine le_antisymm (max_le ((F.roof_bound _ _ i x).trans h.le)
    (F.mem_region.mp hx i).le) (le_max_of_le_left (F.le_roof.mpr ?_))
  intro j
  by_cases he : j = i
  · subst j; exact h.ge
  simp only [gap,pow_zero,one_mul,unit,if_neg he,Int.cast_zero,sub_zero,
    abs_of_pos (F.mem_region.mp hx j)]
  linarith [F.pair_sum hx he]

private theorem missing_hat {x : Plane} (hx : x ∈ Triangle.region F.triangle)
    (h : ∑ i, q i = 1) (hn : pick q = none) : (F.roof 0 q).hat x = 0 := by
  obtain ⟨i,hi⟩ := bad_of_none h hn
  rw [Roof.hat,max_eq_right]
  refine (F.roof_bound _ _ i x).trans ?_
  rw [gap,pow_zero,one_mul,sub_nonpos]
  rcases hi with e|e
  · have a : (q i:ℝ) ≤ -1 := by exact_mod_cast e
    exact le_trans (by linarith [F.mem_region.mp hx i]) (le_abs_self _)
  have a : (2:ℝ) ≤ q i := by exact_mod_cast e
  exact le_trans (by linarith [F.weight_le_one hx i]) (neg_le_abs _)

def localFn : Option (Fin 3) → Plane → ℝ
  | none => 0
  | some i => F.weight i

theorem restrict_hat (hq : Interior d q) (j : Fin (4^d)) {x : Plane}
    (hx : x ∈ Triangle.region (F.leaf d j).triangle) :
    (F.roof d q).hat x = (F.leaf d j).localFn (slot d j q) x := by
  rw [Roof.hat,F.leaf_roof d j]
  change ((F.leaf d j).roof 0 (localLabel d j q)).hat x = _
  unfold slot
  cases h : pick (localLabel d j q) with
  | none => exact (F.leaf d j).missing_hat hx (local_sum hq.2 j) h
  | some i =>
    rw [pick_some.mp h]
    exact (F.leaf d j).unit_hat i hx

def covector (i : Fin 3) : Plane →L[ℝ] ℝ := (F.weight i).linear.toContinuousLinearMap

def normal (i : Fin 3) : Plane := (InnerProductSpace.toDual ℝ Plane).symm (F.covector i)

theorem weight_deriv (i x) : HasFDerivAt (⇑(F.weight i)) (F.covector i) x := by
  rw [(F.weight i).decomp]
  exact (F.covector i).hasFDerivAt.add_const _

def localGrad : Option (Fin 3) → Plane
  | none => 0
  | some i => F.normal i

theorem restrict_grad (hq : Interior d q) (j : Fin (4^d)) {x : Plane}
    (hx : x ∈ Triangle.region (F.leaf d j).triangle) :
    (F.roof d q).grad x = (F.leaf d j).localGrad (slot d j q) := by
  have h := ((Triangle.region_open _).eventually_mem hx).mono
    (fun y hy => F.restrict_hat hq j hy)
  cases e : slot d j q with
  | none =>
    have hz := F.restrict_hat hq j hx
    rw [e] at hz
    rw [Roof.grad,(F.roof d q).diff_zero hz,map_zero]
    rfl
  | some i =>
    rw [e] at h
    have hd := ((F.leaf d j).weight_deriv i x).congr_of_eventuallyEq h
    have hp := (F.leaf d j).mem_region.mp hx i
    have he : (F.roof d q).hat x = (F.leaf d j).weight i x := h.self_of_nhds
    rw [Roof.grad,(F.roof d q).diff_eq (he.symm ▸ hp) hd]
    rfl

end ShapeAnalysis.FEM.Frame
