import ShapeAnalysis.Certificates.Inertia
import ShapeAnalysis.Certificates.PencilSpectrum

/-! Transfer an indexed interval to a semibounded variational problem.
The lower endpoint may be negative. No compact resolvent is assumed.
Identification below the essential spectrum is a separate step. -/
noncomputable section
open Intval2Lean Matrix ShapeAnalysis.Verified
namespace ShapeAnalysis.Schrodinger

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- All upper bounds attained on a whole k-dimensional subspace.
The infimum is the min-max value counted from one. -/
def trialBounds (a b : E → ℝ) (k : ℕ) : Set ℝ :=
  {t | ∃ L : (Fin k → ℝ) →ₗ[ℝ] E, Function.Injective L ∧ ∀ v, a (L v) ≤ t * b (L v)}

def form (A : Reals n n) (x : Fin n → ℝ) := x ⬝ᵥ A.mulVec x

/-- A Galerkin splitting. The cross term need only be bounded in the
direction needed for a lower bound. The tail norm is allowed to vanish. -/
structure Splitting (a b : E → ℝ) (P : Pencil n) (d η : ℝ) where
  trial : (Fin n → ℝ) →ₗ[ℝ] E
  injective : Function.Injective trial
  project : E →ₗ[ℝ] (Fin n → ℝ)
  trialEnergy : ∀ v, a (trial v) = form P.A v
  trialMass : ∀ v, b (trial v) = form P.B v
  mass_pos : ∀ x, x ≠ 0 → 0 < b x
  head : E → ℝ
  tail : E → ℝ
  head_sq : ∀ x, head x ^ 2 = form P.B (project x)
  pythagoras : ∀ x, b x = head x ^ 2 + tail x ^ 2
  remainder : ∀ x, form P.A (project x) + d * tail x ^ 2 -
    2 * η * head x * tail x ≤ a x

variable {a b : E → ℝ} {P : Pencil n} {d η : ℝ} (S : Splitting a b P d η)
include S

/-- Only the finite pencil is submitted to the matrix checker. The Schur
complement condition pays for coupling to all omitted modes. -/
theorem Splitting.enclose (i : Fin n) (box : Box) (l : ℝ)
    (h : Indexed.RankedEigenvalue P.A P.B i box)
    (hd : l < d) (hc : η^2 ≤ ((box.lo:ℝ)-l)*(d-l)) :
    ∃ v, IsGLB (trialBounds a b (i.val+1)) v ∧ l ≤ v ∧ v ≤ box.hi := by
  have hi := (P.ranked_iff i box).mp h
  have il := (P.lower_iff i box.lo).mpr hi.1
  have iu := (P.upper_iff i box.hi).mpr hi.2
  have hu : (box.hi:ℝ) ∈ trialBounds a b (i.val+1) := by
    obtain ⟨f,hf,hpos⟩ := trial_of_inertia (k := i.val+1) _ (show
      Indexed.negIndex ((box.hi:ℝ) • P.B - P.A) + (i.val+1) ≤ n by omega)
    refine ⟨S.trial.comp f, S.injective.comp hf, fun x => ?_⟩
    rw [LinearMap.comp_apply,S.trialEnergy,S.trialMass]
    have ht := hpos x
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] at ht
    exact ht
  have hl : l ∈ lowerBounds (trialBounds a b (i.val+1)) := by
    rintro t ⟨L,hL,h⟩
    have hc' : Indexed.negIndex (P.A - (box.lo:ℝ) • P.B) <
        Module.finrank ℝ (Fin (i.val+1) → ℝ) := by
      rw [Module.finrank_pi,Fintype.card_fin]
      exact Nat.lt_succ_of_le il
    obtain ⟨v,hv,hp⟩ := witness_of_inertia _ hc' (S.project.comp L)
    rw [LinearMap.comp_apply,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg] at hp
    change (box.lo:ℝ) * form P.B (S.project (L v)) ≤ form P.A (S.project (L v)) at hp
    rw [← S.head_sq] at hp
    have ht : 2*η*S.head (L v)*S.tail (L v) ≤
        ((box.lo:ℝ)-l)*S.head (L v)^2 + (d-l)*S.tail (L v)^2 := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
      linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (S.head (L v))),
        sq_nonneg (η*S.head (L v) - (d-l)*S.tail (L v))]
    apply le_of_mul_le_mul_right _ (S.mass_pos (L v) (fun e => hv (hL (e.trans (map_zero L).symm))))
    have h' := h v
    rw [S.pythagoras] at h' ⊢
    linarith only [h',hp,ht,S.remainder (L v)]
  have spec := isGLB_csInf (show (trialBounds a b (i.val+1)).Nonempty from ⟨_,hu⟩) ⟨_,hl⟩
  exact ⟨_,spec,spec.2 hl,spec.1 hu⟩

end ShapeAnalysis.Schrodinger
