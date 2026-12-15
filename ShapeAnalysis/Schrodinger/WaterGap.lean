import ShapeAnalysis.Schrodinger.WaterEigenvalue
import Intval2Lean.Positivity

/-! A posteriori spectral test using one normalized state, a residual
bound and coercivity on its mass-orthogonal complement. -/
noncomputable section
open Intval2Lean Matrix
namespace ShapeAnalysis.Schrodinger.Water.Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Space} (P : Realization x E)

/-- Finite block estimate on the orthogonal complement. Coordinates
can include a bound on the norm of the omitted part. The enclosure and
the estimate on *all* vectors are separate from the rational LDL test. -/
structure Complement (e : E) (μ κ : ℝ) (n : ℕ) where
  boxes : Boxes n n
  factor : Rats n n
  pivots : Fin n → ℚ
  check : Quad.LDLCheck boxes factor pivots
  estimate : ∀ y, P.m e y = 0 → ∃ (A : Reals n n) (v : Fin n → ℝ),
    A.IsHermitian ∧ Encloses boxes A ∧
    κ*‖y‖^2 + v ⬝ᵥ A.mulVec v ≤ P.a y y - μ * P.m y y

variable {e : E} {μ κ η δ : ℝ} {n : ℕ}

theorem complement_lower (C : P.Complement e μ κ n) {y : E} (hy : P.m e y = 0) :
    κ*‖y‖^2 ≤ P.a y y - μ*P.m y y := by
  obtain ⟨A,v,hA,hi,hb⟩ := C.estimate y hy
  have hp := (Quad.ldl_psd C.factor C.pivots C.check hi hA).dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hp
  exact le_trans (le_add_of_nonneg_right hp) hb

/-- The residual is measured in the dual of the form norm. -/
def residual (e : E) (μ : ℝ) := P.a e - μ • P.m e

theorem split_lower (hm : P.m e e = 1) (ha : P.a e e = μ)
    (C : P.Complement e μ κ n) (hr : ‖P.residual e μ‖ ≤ η) (z : E) :
    let t := P.m e z
    let y := z - t • e
    κ*‖y‖^2 - 2*|t| *η*‖y‖ ≤ P.a z z - μ*P.m z z ∧ t^2 ≤ P.m z z := by
  let t := P.m e z
  let y := z - t • e
  have he : z = y + t • e := by simp [y]
  have hy : P.m e y = 0 := by simp [y,hm,t]
  have hmy : 0 ≤ P.m y y := by
    by_cases h : y = 0
    · simp [h]
    exact (P.mpos y h).le
  have hm' : P.m z z = P.m y y + t^2 := by
    rw [he]
    simp [map_add,map_smul,hy,P.m_symm y e,hm,sq]
  have ha' : P.a z z = P.a y y + 2*t*P.a e y + t^2*μ := by
    rw [he]
    simp [map_add,map_smul,ha,P.a_symm y e]
    ring
  have hi := (P.residual e μ).le_opNorm y
  simp [residual,hy,Real.norm_eq_abs] at hi
  have hb := hi.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg y))
  have hh := (neg_le_abs (t*P.a e y)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg t) :
      |t*P.a e y| ≤ |t| *(η*‖y‖))
  change κ*‖y‖^2 - 2*|t| *η*‖y‖ ≤ _ ∧ t^2 ≤ _
  constructor
  · linarith only [P.complement_lower C hy,hh,ha',congrArg (fun a => μ*a) hm']
  · linarith

private theorem cost (hk : 0 < κ) (hd : η^2 ≤ δ*κ) (r t : ℝ) :
    0 ≤ κ*r^2 - 2*|t| *η*r + δ*t^2 := by
  apply nonneg_of_mul_nonneg_left _ hk
  have he : |t|^2 = t^2 := sq_abs _
  linarith only [sq_nonneg (κ*r-|t| *η),mul_le_mul_of_nonneg_right hd (sq_nonneg t),
    congrArg (fun a => a*η^2) he]

theorem enclosure (hx : x ∈ shapes) (v : {w : Wave 10 // Trial spin w})
    (ha : energy (system x) v.val = μ) (hk : 0 < κ)
    (C : P.Complement (P.embed v) μ κ n) (hr : ‖P.residual (P.embed v) μ‖ ≤ η)
    (hd : η^2 ≤ δ*κ) : μ-δ ≤ value x ∧ value x ≤ μ := by
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((sq_nonneg η).trans hd) hk
  refine ⟨(value_spec hx).2.2.2 ?_,(BO.upper _ (value_spec hx) v.property).trans_eq ha⟩
  rintro _ ⟨u,hu,rfl⟩
  let w : {w : Wave 10 // Trial spin w} := ⟨u,hu⟩
  let t := P.m (P.embed v) (P.embed w)
  have ⟨hl,ht⟩ := P.split_lower (P.unit v) ((P.energy_eq v).trans ha) C hr (P.embed w)
  rw [P.energy_eq,P.unit] at hl
  rw [P.unit] at ht
  change μ-δ ≤ energy (system x) w.val
  linarith only [hl,mul_le_mul_of_nonneg_left ht hδ,
    cost hk hd ‖P.embed w - t • P.embed v‖ t]

/-- Pin the trial direction and upgrade complement control to coercivity
on the full form domain. The size of the update follows from the same
residual bound used to enclose the spectral bottom. -/
theorem pin (hm : P.m e e = 1) (ha : P.a e e = μ) (hk : 0 < κ)
    (C : P.Complement e μ κ n) (hr : ‖P.residual e μ‖ ≤ η)
    (hd : η^2 ≤ δ*κ) :
    IsCoercive (P.lifted μ (Real.sqrt (κ/2+2*δ) • P.m e)) := by
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((sq_nonneg η).trans hd) hk
  refine ⟨κ/(4*(1+‖e‖^2)),by positivity,?_⟩
  intro z
  let t := P.m e z
  let y := z - t • e
  have hn : ‖z‖^2 ≤ 2*(1+‖e‖^2)*(‖y‖^2+t^2) := by
    have hi : ‖z‖ ≤ ‖y‖ + |t| * ‖e‖ := by
      have h := norm_add_le y (t • e)
      rwa [show y + t • e = z from sub_add_cancel _ _,norm_smul,Real.norm_eq_abs] at h
    have hq := pow_le_pow_left₀ (norm_nonneg _) hi 2
    have hl := sq_nonneg (‖y‖-|t| * ‖e‖)
    rw [add_sq,mul_pow,sq_abs] at hq
    rw [sub_sq,mul_pow,sq_abs] at hl
    linarith only [hq,hl,sq_nonneg t,mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖e‖)]
  have hb : κ/2*(‖y‖^2+t^2) ≤
      P.lifted μ (Real.sqrt (κ/2+2*δ) • P.m e) z z := by
    rw [lifted_apply,_root_.smul_apply,smul_eq_mul,← sq,mul_pow,Real.sq_sqrt (by positivity)]
    have hi : κ*‖y‖^2 - 2*|t| * η*‖y‖ ≤ P.a z z - μ*P.m z z :=
      (P.split_lower hm ha C hr z).1
    have hh := cost (show 0 < κ/2 by positivity)
      (show η^2 ≤ (2*δ)*(κ/2) by linarith) ‖y‖ t
    change κ/2*(‖y‖^2+t^2) ≤ P.a z z - μ*P.m z z + (κ/2+2*δ)*t^2
    linarith only [hi,hh]
  apply le_trans _ hb
  rw [mul_assoc,← sq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hn hk.le]

/-- The same check encloses the bottom and supplies an eigenvector.
No exact eigenspace, separation from another computed eigenvalue, or
compact resolvent is input. -/
theorem certified_ground [CompleteSpace E]
    (hx : x ∈ shapes) (v : {w : Wave 10 // Trial spin w})
    (ha : energy (system x) v.val = μ) (hk : 0 < κ)
    (C : P.Complement (P.embed v) μ κ n) (hr : ‖P.residual (P.embed v) μ‖ ≤ η)
    (hd : η^2 ≤ δ*κ) :
    (μ-δ ≤ value x ∧ value x ≤ μ) ∧
    ∃ u : E, u ≠ 0 ∧ (∀ w, P.a u w = value x * P.m u w) ∧
      ∀ z, (∀ w, P.a z w = value x * P.m z w) → ∃ t : ℝ, z = t • u := by
  have hp := P.pin (P.unit v) ((P.energy_eq v).trans ha) hk C hr hd
  rw [← ha] at hp
  obtain ⟨u,hu,he,hs⟩ := P.ground hx v.property hp
  exact ⟨P.enclosure hx v ha hk C hr hd,u,hu,he,fun z hz => ⟨_,hs z hz⟩⟩

end ShapeAnalysis.Schrodinger.Water.Realization
