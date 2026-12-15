import ShapeAnalysis.Numerics.FEM.P1Estimate
import ShapeAnalysis.Numerics.FEM.P1Pencil

/-! Nodal interpolation into the assembled zero-trace space. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
open ShapeAnalysis.FEM.Lattice

private theorem child_surjective (d : ℕ) (k : Option (Fin 3)) (p : Label) :
    ∃ q, child d q k = p := by
  cases k with
  | none => exact ⟨fun i => 2^d - p i,by ext i; simp [child]⟩
  | some j => exact ⟨fun i => p i + if i = j then 2^d else 0,by ext i; simp [child]⟩

theorem Lattice.local_surjective (d : ℕ) (j : Fin (4^d)) :
    Function.Surjective (localLabel d j) := by
  induction d with
  | zero => exact fun p => ⟨p,rfl⟩
  | succ d ih =>
    intro p
    obtain ⟨r,hr⟩ := ih (Frame.address d j).2 p
    obtain ⟨q,hq⟩ := child_surjective d (Frame.address d j).1 r
    exact ⟨q,by rw [localLabel,hq,hr]⟩

namespace Frame
variable (F : Frame) {d n : ℕ}

theorem leaf_subset (d : ℕ) (j : Fin (4^d)) : (F.leaf d j).hull ⊆ F.hull := by
  induction d generalizing F with
  | zero => exact Subset.rfl
  | succ d ih =>
    rw [leaf]
    refine (ih _ _).trans ?_
    exact (subset_iUnion (fun i => (F.quarter i).hull) _).trans F.quarter_cover.subset

theorem slot_vertex (j : Fin (4^d)) (q : Label) (a : Fin 3) :
    slot d j q = some a ↔
      ∀ i, (2:ℝ)^d * F.weight i ((F.leaf d j).vertex a) = q i := by
  rw [slot,pick_some]
  have H (i) := F.leaf_gap d j q i ((F.leaf d j).vertex a)
  simp only [gap,pow_zero,one_mul,node] at H
  constructor
  · intro e i
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    rw [H,e]
    simp [Lattice.unit]
  · intro e
    ext i
    have h := H i
    rw [e,sub_self,abs_zero,eq_comm,abs_eq_zero,sub_eq_zero] at h
    have : (localLabel d j q i : ℝ) = (Lattice.unit a i : ℝ) := by
      simpa [Lattice.unit] using h.symm
    exact_mod_cast this

/-- Values at the interior nodes in the order of the pencil. -/
def samples (E : Numbering d n) (f : Plane → ℝ) (i : Fin n) :=
  f (F.location d (E.node i))

def VanishesOnEdges (f : Plane → ℝ) :=
  ∀ x ∈ F.hull, x ∉ F.triangle.region → f x = 0

variable {E : Numbering d n} {f : Plane → ℝ}

theorem samples_slot (hE : E.Full) (hb : F.VanishesOnEdges f)
    (j : Fin (4^d)) (a : Fin 3) :
    (∑ i, if slot d j (E.node i) = some a then F.samples E f i else 0) =
      f ((F.leaf d j).vertex a) := by
  let x := (F.leaf d j).vertex a
  obtain ⟨q,hq⟩ := local_surjective d j (Lattice.unit a)
  have hs : slot d j q = some a := pick_some.mpr hq
  have hw : ∀ i, (2:ℝ)^d * F.weight i x = q i := (F.slot_vertex j q a).mp hs
  have hl : F.location d q = x := by
    unfold location
    rw [← F.reconstruct x]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hw i,mul_div_cancel_left₀ _ (by positivity)]
  have he (r : Label) : slot d j r = some a ↔ r = q := by
    constructor
    · intro hr
      ext i
      have hi : (r i:ℝ) = q i := ((F.slot_vertex j r a).mp hr i).symm.trans (hw i)
      exact_mod_cast hi
    · rintro rfl
      exact hs
  simp only [he]
  by_cases hx : x ∈ F.triangle.region
  · have hi : Interior d q := by
      constructor
      · intro i
        have hp : (0:ℝ) < q i := by rw [← hw i]; exact mul_pos (by positivity) (F.mem_region.mp hx i)
        exact_mod_cast hp
      · have h : (∑ i, (q i : ℝ)) = (2:ℝ)^d := by
          simp only [← hw,← Finset.mul_sum,F.total,mul_one]
        exact_mod_cast h
    obtain ⟨k,hk⟩ := hE q hi
    have he' (i) : E.node i = q ↔ i = k := hk ▸ E.injective.eq_iff
    simp only [he',Finset.sum_ite_eq',Finset.mem_univ,if_true,samples,hk,hl]
    rfl
  · have hn (i) : E.node i ≠ q := by
      intro h
      have hm := F.location_mem (E.interior i)
      rw [h,hl] at hm
      exact hx hm
    have hv : x ∈ F.hull := F.leaf_subset d j (subset_convexHull ℝ _ (mem_range_self a))
    simp only [if_neg (hn _),Finset.sum_const_zero]
    exact (hb x hv hx).symm

theorem samples_grad (hE : E.Full) (hb : F.VanishesOnEdges f) (j : Fin (4^d)) :
    ⇑(gradZero F.dom (F.interpolate E (F.samples E f))) =ᵐ[(F.leaf d j).dom.measure]
      fun _ => (F.leaf d j).nodalGrad f := by
  rw [interpolate_apply,map_sum]
  simp only [map_smul]
  let z := F.samples E f
  let T := F.leaf d j
  let u := fun i => z i • gradZero F.dom (F.basis (E.interior i))
  have hi (i) : ⇑(u i) =ᵐ[T.dom.measure] fun _ =>
      z i • T.localGrad (slot d j (E.node i)) := by
    filter_upwards [ae_mono ((F.grid d).le j)
      (Lp.coeFn_smul (z i) (gradZero F.dom (F.basis (E.interior i)))),
      ae_mono ((F.grid d).le j) (F.basis_grad (E.interior i)),ae_inside T.dom] with x h h' hx
    change (z i • gradZero F.dom (F.basis (E.interior i))) x = _
    rw [h,Pi.smul_apply,h',F.restrict_grad (E.interior i) j hx]
  filter_upwards [ae_mono ((F.grid d).le j) (Lp.coeFn_finsetSum Finset.univ u),
    ae_all_iff.mpr hi] with x hx hy
  change (∑ i, u i) x = T.nodalGrad f
  rw [hx,Finset.sum_apply]
  simp only [hy]
  change _ = ∑ a, f ((F.leaf d j).vertex a) • T.normal a
  simp only [← F.samples_slot hE hb j,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : slot d j (E.node i) <;> simp [localGrad,ite_smul,z]

/-- The assembled interpolant uses exactly the interior rows of E.
The gradient can be supplied as a weak representative or a test gradient. -/
theorem interpolation_sq (hE : E.Full) (hb : F.VanishesOnEdges f)
    (hf : ContDiff ℝ ∞ f) {D : ℝ} (hd : ∀ i k, ‖F.vertex i - F.vertex k‖ ≤ D)
    {g : EuclideanGradL2 F.dom}
    (hg : ⇑g =ᵐ[F.dom.measure] fun x =>
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x)) :
    ‖gradZero F.dom (F.interpolate E (F.samples E f)) - g‖^2 ≤
      F.p1Cost D / 4^d * ∫ x, Cell.curvature f x ∂F.dom.measure := by
  let u := gradZero F.dom (F.interpolate E (F.samples E f))
  have hi : Integrable (fun x => ‖(u-g) x‖^2) F.dom.measure :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (u-g)) (by decide)
  rw [norm_L2_sq (u-g) (Filter.EventuallyEq.refl _ _),(F.grid d).sum_integral hi,
    (F.grid d).sum_integral (int_cont _ (Cell.curvature_continuous hf)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hd' (i k) : ‖(F.leaf d j).vertex i - (F.leaf d j).vertex k‖ ≤ D / 2^d := by
    rw [leaf_length]
    exact div_le_div_of_nonneg_right (hd i k) (by positivity)
  rw [← F.leaf_cost D d j]
  refine le_trans (le_of_eq ?_) ((F.leaf d j).nodal_error hf hd')
  apply integral_congr_ae
  filter_upwards [ae_mono ((F.grid d).le j) (Lp.coeFn_sub u g),
    F.samples_grad hE hb j,ae_mono ((F.grid d).le j) hg] with x hx hy hz
  rw [hx,Pi.sub_apply,show u x = _ from hy,hz]

end Frame
end ShapeAnalysis.FEM
