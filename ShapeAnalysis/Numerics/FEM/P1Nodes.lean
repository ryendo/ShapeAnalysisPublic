import ShapeAnalysis.Numerics.FEM.P1Moments
import ShapeAnalysis.Analysis.LocalHat

/-! Interior hats are the positive parts of minima of six affine functions.
Their nodal and boundary values are proved before passage to L² classes. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)
open ShapeAnalysis.FEM.Lattice
variable {d : ℕ} {q : Label}

def offsetForm (d : ℕ) (q : Label) (i : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  ((2:ℝ)^d) • F.weight i - AffineMap.const ℝ Plane (q i : ℝ)

private def strip (a : Plane →ᵃ[ℝ] ℝ) : Roof :=
  (Roof.plane (AffineMap.const ℝ Plane 1 + a)).meet
    (Roof.plane (AffineMap.const ℝ Plane 1 - a))

theorem strip_eq (a : Plane →ᵃ[ℝ] ℝ) (x : Plane) : (strip a).f x = 1 - |a x| := by
  change min (1+a x) (1-a x) = _
  rcases le_total 0 (a x) with h|h
  · rw [abs_of_nonneg h,min_eq_right (by linarith)]
  rw [abs_of_nonpos h,min_eq_left (by linarith)]
  ring

def roof (d : ℕ) (q : Label) : Roof :=
  (strip (F.offsetForm d q 0)).meet ((strip (F.offsetForm d q 1)).meet (strip (F.offsetForm d q 2)))

def gap (d : ℕ) (q : Label) (i : Fin 3) (x : Plane) := |(2:ℝ)^d * F.weight i x - q i|

theorem roof_eq (d : ℕ) (q : Label) (x : Plane) :
    (F.roof d q).f x = min (1 - F.gap d q 0 x)
      (min (1 - F.gap d q 1 x) (1 - F.gap d q 2 x)) := by
  unfold roof
  simp only [Roof.meet,strip_eq]
  rfl

theorem le_roof {a : ℝ} {x : Plane} : a ≤ (F.roof d q).f x ↔
    ∀ i, a ≤ 1 - F.gap d q i x := by
  simp [roof_eq,Fin.forall_fin_succ]

theorem roof_bound (d : ℕ) (q : Label) (i : Fin 3) (x : Plane) :
    (F.roof d q).f x ≤ 1 - F.gap d q i x := F.le_roof.mp le_rfl i

theorem roof_inside (hq : Interior d q) (x) (h : 0 < (F.roof d q).f x) :
    x ∈ (F.dom.carrier : Set Plane) := by
  refine F.mem_region.mpr fun i => ?_
  have e := h.trans_le (F.roof_bound d q i x)
  have ha : (1:ℝ) ≤ q i := by exact_mod_cast (show (1:ℤ) ≤ q i by have := hq.1 i; omega)
  apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ 2^d)
  unfold gap at e
  linarith [neg_le_abs ((2:ℝ)^d * F.weight i x - q i)]

theorem realize_hat (hq : Interior d q) :
    ∃ w : zeroGraph F.dom, ⇑(valueZero _ w) =ᵐ[F.dom.measure] (F.roof d q).hat ∧
      ⇑(gradZero _ w) =ᵐ[F.dom.measure] (F.roof d q).grad := by
  apply (F.roof d q).realization (F.roof_inside hq)
  intro x
  exact (F.roof_bound d q 0 x).trans (sub_le_self _ (abs_nonneg _))

def location (d : ℕ) (q : Label) : Plane := ∑ i, ((q i:ℝ) / 2^d) • F.vertex i

theorem weight_location (hq : Interior d q) (i : Fin 3) :
    (2:ℝ)^d * F.weight i (F.location d q) = q i := by
  let w := fun j => (q j:ℝ) / 2^d
  have hw : ∑ j, w j = 1 := by
    unfold w
    rw [← Finset.sum_div,← Int.cast_sum,hq.2]
    push_cast
    exact div_self (by positivity)
  have h := Finset.map_affineCombination Finset.univ F.vertex w hw (F.weight i)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
  change (2:ℝ)^d * F.weight i (∑ j, w j • F.vertex j) = _
  rw [h]
  simp [F.node,w]
  field_simp

theorem location_mem (hq : Interior d q) : F.location d q ∈ Triangle.region F.triangle := by
  refine F.mem_region.mpr fun i => ?_
  have h : (0:ℝ) < q i := by exact_mod_cast hq.1 i
  rw [← F.weight_location hq i] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem nodal (hq : Interior d q) (p : Label) :
    (F.roof d p).hat (F.location d q) = if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst p
    simp [Roof.hat,roof_eq,gap,F.weight_location hq]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h,Roof.hat,max_eq_right]
  apply (F.roof_bound d p i _).trans
  rw [gap,F.weight_location hq,sub_nonpos]
  have hu : (1:ℤ) ≤ |q i - p i| := Int.one_le_abs (sub_ne_zero.mpr hi.symm)
  exact_mod_cast hu

end ShapeAnalysis.FEM.Frame
