import ShapeAnalysis.Schrodinger.WaterAttainment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! From a variational infimum to an attained electronic eigenvalue.
A completed form domain and a coercivity estimate after adding one
square suffice. These analytic inputs are explicit hypotheses. -/
noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ShapeAnalysis.Schrodinger.Water

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hilbert form coordinates at one nuclear geometry. The norm dominates
the mass norm. The image of the admissible states is dense on the mass
unit sphere and the two forms agree there with the physical problem. -/
structure Realization (x : Space) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  a : E →L[ℝ] E →L[ℝ] ℝ
  m : E →L[ℝ] E →L[ℝ] ℝ
  a_symm : ∀ v w, a v w = a w v
  m_symm : ∀ v w, m v w = m w v
  mpos : ∀ v, v ≠ 0 → 0 < m v v
  mle : ∀ v, m v v ≤ ‖v‖^2
  embed : {u : Wave 10 // Trial spin u} → E
  overlap : ∀ u v, m (embed u) (embed v) = ∫ z, u.val z * v.val z
  energy_eq : ∀ u, a (embed u) (embed u) = energy (system x) u.val
  dense : ∀ v, m v v = 1 → v ∈ closure (range embed)

namespace Realization

variable {x : Space} (P : Realization x E)

theorem unit (u : {u : Wave 10 // Trial spin u}) : P.m (P.embed u) (P.embed u) = 1 := by
  rw [P.overlap]
  simpa only [sq] using u.property.unit

/-- The rank-one addition f(v) f(w) may compensate for the lowest
mode. No eigenfunction or spectral value is used to select f. -/
def lifted (t : ℝ) (f : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  P.a - t • P.m + f.smulRight f

theorem lifted_apply (t : ℝ) (f : E →L[ℝ] ℝ) (u v : E) :
    P.lifted t f u v = P.a u v - t*P.m u v + f u * f v := by
  simp [lifted]

theorem lifted_symm (t : ℝ) (f : E →L[ℝ] ℝ) (u v : E) :
    P.lifted t f u v = P.lifted t f v u := by
  rw [lifted_apply,lifted_apply,P.a_symm u v,P.m_symm u v,mul_comm (f u)]

theorem lower_form (hx : x ∈ shapes) (v : E) : value x * P.m v v ≤ P.a v v := by
  by_cases hv : v = 0
  · simp [hv]
  have hm := P.mpos v hv
  let r := (Real.sqrt (P.m v v))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hu : P.m (r • v) (r • v) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,← sq]
    unfold r
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  have hf : IsClosed {z | value x * P.m z z ≤ P.a z z} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h : range P.embed ⊆ {z | value x * P.m z z ≤ P.a z z} := by
    rintro _ ⟨u,rfl⟩
    change value x * P.m (P.embed u) (P.embed u) ≤ P.a (P.embed u) (P.embed u)
    rw [P.unit,P.energy_eq,mul_one]
    exact BO.upper _ (value_spec hx) u.property
  have hs : value x * P.m (r • v) (r • v) ≤ P.a (r • v) (r • v) :=
    closure_minimal h hf (P.dense _ hu)
  simp only [map_smul,smul_apply,smul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (mul_pos hr hr)
  linarith only [hs]

theorem coercive_at_bottom (hx : x ∈ shapes) {f : E →L[ℝ] ℝ}
    {v : Wave 10} (hv : Trial spin v)
    (gap : IsCoercive (P.lifted (energy (system x) v) f)) :
    IsCoercive (P.lifted (value x) f) := by
  obtain ⟨κ,hκ,h⟩ := gap
  refine ⟨κ,hκ,fun w => (h w).trans ?_⟩
  have hm : 0 ≤ P.m w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (P.mpos w hw).le
  rw [lifted_apply,lifted_apply]
  linarith only [mul_le_mul_of_nonneg_right (BO.upper _ (value_spec hx) hv) hm]

variable [CompleteSpace E]

private theorem solve {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsCoercive B)
    (f : E →L[ℝ] ℝ) : ∃ u, ∀ w, B u w = f w := by
  let L := h.continuousLinearEquivOfBilin
  refine ⟨L.symm ((toDual ℝ E).symm f),?_⟩
  intro w
  rw [← h.continuousLinearEquivOfBilin_apply]
  change ⟪L (L.symm _),w⟫ = _
  rw [L.apply_symm_apply,toDual_symm_apply]

omit [CompleteSpace E] in
private theorem saturate (hx : x ∈ shapes) {f : E →L[ℝ] ℝ}
    (h : IsCoercive (P.lifted (value x) f)) {u : E}
    (hu : ∀ w, P.lifted (value x) f u w = f w) : f u = 1 := by
  let B := P.lifted (value x) f
  obtain ⟨κ,hκ,hco⟩ := h
  have hs (w : E) : B w u = f w := (P.lifted_symm _ _ _ _).trans (hu w)
  have hp (w : E) : 0 ≤ B w w :=
    (mul_nonneg (mul_nonneg hκ.le (norm_nonneg _)) (norm_nonneg _)).trans (hco w)
  have hi : f u ≤ 1 := by
    have he := hu u
    rw [lifted_apply] at he
    nlinarith only [he,P.lower_form hx u,sq_nonneg (f u - 1)]
  by_contra hn
  have ht := lt_of_le_of_ne hi hn
  have hgap : 0 < (1-f u)*κ/(2-f u) :=
    div_pos (mul_pos (by linarith) hκ) (by linarith)
  have ha : value x + (1-f u)*κ/(2-f u) ≤ value x := by
    apply (value_spec hx).2.2.2
    rintro _ ⟨v,hv,rfl⟩
    let z := P.embed ⟨v,hv⟩
    have hm : P.m z z = 1 := P.unit _
    have he : P.a z z = energy (system x) v := P.energy_eq _
    have hk : κ ≤ B z z := by
      have hle := P.mle z
      rw [hm] at hle
      exact (show κ ≤ κ*‖z‖*‖z‖ from by nlinarith only [mul_le_mul_of_nonneg_left hle hκ.le]).trans (hco z)
    have hj := hp (z - f z • u)
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul] at hj
    have hl : B u z = f z := hu z
    have hh : B u u = f u := hu u
    rw [hs,hl,hh] at hj
    have hr : B z z = energy (system x) v - value x + f z * f z := by
      unfold B
      rw [lifted_apply,hm,he,mul_one]
    rw [add_comm (value x),← le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < 2-f u)]
    linarith only [hj,mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hi),
      congrArg (fun t => (2-f u)*t) hr]
  linarith

/-- A weak eigenfunction at the variational bottom, with a one-dimensional
kernel. A trial state and a coercive rank-one update suffice. -/
theorem ground (hx : x ∈ shapes) {f : E →L[ℝ] ℝ}
    {v : Wave 10} (hv : Trial spin v)
    (gap : IsCoercive (P.lifted (energy (system x) v) f)) :
    ∃ u : E, u ≠ 0 ∧ (∀ w, P.a u w = value x * P.m u w) ∧
      ∀ z, (∀ w, P.a z w = value x * P.m z w) → z = f z • u := by
  have h := P.coercive_at_bottom hx hv gap
  obtain ⟨u,hu⟩ := solve h f
  have he := P.saturate hx h hu
  refine ⟨u,fun hz => by simp [hz] at he,?_,?_⟩
  · intro w
    have hi := hu w
    rw [lifted_apply,he] at hi
    linarith
  · intro z hz
    apply h.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro w
    rw [h.continuousLinearEquivOfBilin_apply,h.continuousLinearEquivOfBilin_apply,
      map_smul,smul_apply,smul_eq_mul,hu,lifted_apply,hz,sub_self,zero_add]

variable {s : ℝ}

/-- In form coordinates this maps g to the unique z satisfying
a(z,w) + s m(z,w) = m(g,w) for all w. -/
def resolvent (h : IsCoercive (P.a + s • P.m)) : E →L[ℝ] E :=
  h.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (continuousLinearMapOfBilin P.m)

theorem resolvent_eq (h : IsCoercive (P.a + s • P.m)) (g w : E) :
    P.a (P.resolvent h g) w + s*P.m (P.resolvent h g) w = P.m g w := by
  change (P.a + s • P.m) (P.resolvent h g) w = _
  rw [← h.continuousLinearEquivOfBilin_apply]
  change ⟪h.continuousLinearEquivOfBilin (h.continuousLinearEquivOfBilin.symm _),w⟫ = _
  rw [h.continuousLinearEquivOfBilin.apply_symm_apply]
  exact continuousLinearMapOfBilin_apply P.m g w

theorem eigen_upper (hx : x ∈ shapes) (h : IsCoercive (P.a + s • P.m))
    (hp : 0 < value x + s) :
    ∀ t : ℝ, Module.End.HasEigenvalue (P.resolvent h).toLinearMap t → t ≤ (value x+s)⁻¹ := by
    intro t ht
    obtain ⟨z,hz⟩ := ht.exists_hasEigenvector
    have heq : P.resolvent h z = t • z := Module.End.mem_eigenspace_iff.mp hz.1
    have hi := P.resolvent_eq h z z
    rw [heq,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul] at hi
    rcases le_or_gt t 0 with h'|h'
    · exact h'.trans (inv_pos.mpr hp).le
    rw [← one_div,le_div_iff₀ hp]
    apply le_of_mul_le_mul_right _ (P.mpos z hz.2)
    linarith only [hi,mul_le_mul_of_nonneg_left (P.lower_form hx z) h'.le]

theorem eigenvalue (hx : x ∈ shapes) (h : IsCoercive (P.a + s • P.m))
    {f : E →L[ℝ] ℝ} {v : Wave 10} (hv : Trial spin v)
    (gap : IsCoercive (P.lifted (energy (system x) v) f)) :
    0 < value x + s ∧ Module.End.HasEigenvalue (P.resolvent h).toLinearMap (value x+s)⁻¹ ∧
    ∀ t : ℝ, Module.End.HasEigenvalue (P.resolvent h).toLinearMap t → t ≤ (value x+s)⁻¹ := by
  obtain ⟨u,hu,he,_⟩ := P.ground hx hv gap
  have hp : 0 < value x + s := by
    obtain ⟨c,hc,hco⟩ := h
    have hi := (mul_pos (mul_pos hc (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hu)).trans_le (hco u)
    change 0 < P.a u u + s*P.m u u at hi
    rw [he,← add_mul] at hi
    exact pos_of_mul_pos_left hi (P.mpos u hu).le
  refine ⟨hp,?_,?_⟩
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := u)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hu⟩
    change P.resolvent h u = (value x+s)⁻¹ • u
    apply h.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro w
    rw [h.continuousLinearEquivOfBilin_apply,h.continuousLinearEquivOfBilin_apply]
    change P.a (P.resolvent h u) w + s*P.m (P.resolvent h u) w =
      P.a ((value x+s)⁻¹ • u) w + s*P.m ((value x+s)⁻¹ • u) w
    rw [P.resolvent_eq,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,he]
    field_simp
  · exact P.eigen_upper hx h hp

end Realization
/-- Nuclear shape optimization as maximization of a resolvent eigenvalue.
The shift 501 is valid since V ≥ -500. Only the optimizing geometries
need the rank-one test, not every geometry at dissociation. -/
theorem spectral_angle [CompleteSpace E]
    (P : ∀ x : shapes, Realization x.val E)
    (shift : ∀ x, IsCoercive ((P x).a + (501:ℝ) • (P x).m))
    (gap : ∀ x : shapes, IsMinOn value shapes x.val →
      ∃ (v : Wave 10) (f : E →L[ℝ] ℝ), Trial spin v ∧
        IsCoercive ((P x).lifted (energy (system x.val) v) f))
    (attain : reaches univ)
    (exclude : ∀ B > 0, ∃ b ∈ upperBounds (scores B (Ioo 104 105)ᶜ),
      ∃ q ∈ sectionShapes, ∃ u, Trial spin u ∧ b < gain q u) :
    let R := fun x => ((P x).resolvent (shift x)).toLinearMap
    (∃ x : shapes, Module.End.HasEigenvalue (R x) (optimum+501)⁻¹) ∧
    (∀ x : shapes, ∀ t, Module.End.HasEigenvalue (R x) t → t ≤ (optimum+501)⁻¹) ∧
    (∀ x : shapes, Module.End.HasEigenvalue (R x) (optimum+501)⁻¹ ↔
      IsMinOn value shapes x.val) ∧
    ∀ x : shapes, Module.End.HasEigenvalue (R x) (optimum+501)⁻¹ →
      bondAngle x.val ∈ Ioo 104 105 := by
  obtain ⟨⟨z,hz,_,hm⟩,ha⟩ := angle_optimization_iff.mpr ⟨attain,exclude⟩
  have hp : 0 < optimum + 501 := by linarith [optimum_spec.2.1]
  have hx (x : shapes) : 0 < value x.val + 501 := by linarith [optimum_le x.property]
  have hi (x : shapes) := (P x).eigen_upper x.property (shift x) (hx x)
  have he (x : shapes) :
      Module.End.HasEigenvalue ((P x).resolvent (shift x)).toLinearMap (optimum+501)⁻¹ ↔
        IsMinOn value shapes x.val := by
    constructor
    · intro ht
      have hl := (inv_le_inv₀ hp (hx x)).mp (hi x _ ht)
      exact (optimal_iff x.property).mpr (le_antisymm (by linarith) (optimum_le x.property))
    · intro h
      obtain ⟨v,f,hv,hg⟩ := gap x h
      rw [← (optimal_iff x.property).mp h]
      exact ((P x).eigenvalue x.property (shift x) hv hg).2.1
  refine ⟨⟨⟨z,hz⟩,(he ⟨z,hz⟩).mpr hm⟩,?_,he,
    fun x h => ha x.val x.property ((he x).mp h)⟩
  intro x t ht
  exact (hi x _ ht).trans (inv_anti₀ hp (by linarith [optimum_le x.property]))

end ShapeAnalysis.Schrodinger.Water
