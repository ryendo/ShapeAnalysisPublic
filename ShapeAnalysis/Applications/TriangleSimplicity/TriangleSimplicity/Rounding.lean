import TriangleSimplicity.Mixed

/-! A posteriori row tests for rationally rounded factors. -/
noncomputable section
namespace TriangleSimplicity.Certificates
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.Verified
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix

open Finset
variable {n : ℕ}

def reserve (E : Reals n n) (i : Fin n) := ∑ j, (|E i j| + |E j i|)/2

private theorem local_loss (x y c : ℝ) :
    0 ≤ |c|/2*x^2 + |c|/2*y^2 + x*(c*y) := by
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (x+y))]
  rw [abs_of_nonpos h]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x-y))]

theorem loss (E : Reals n n) (z : Fin n → ℝ) :
    0 ≤ (∑ i, reserve E i * (z i)^2) + z ⬝ᵥ E.mulVec z := by
  have he : 0 ≤ ∑ i, ∑ j, (|E i j|/2*(z i)^2 + |E i j|/2*(z j)^2 + z i*(E i j*z j)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => local_loss _ _ _
  simp only [sum_add_distrib] at he
  rw [sum_comm (f := fun i j => |E i j|/2*(z j)^2)] at he
  simpa only [reserve,dotProduct,mulVec,sum_mul,mul_sum,add_div,add_mul,sum_add_distrib] using he

theorem lower_form {A C E : Reals n n} {d : Fin n → ℝ}
    (he : A = C + diagonal d + E) (h : ∀ i, reserve E i ≤ d i) (z : Fin n → ℝ) :
    z ⬝ᵥ C.mulVec z ≤ z ⬝ᵥ A.mulVec z := by
  have e : (∑ i, reserve E i * (z i)^2) ≤ z ⬝ᵥ (diagonal d).mulVec z := by
    rw [dotProduct]
    refine sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal]
    nlinarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (z i))]
  rw [he,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add]
  linarith only [e,loss E z]

/-- A one-sided form check suffices for the conforming upper enclosure too. -/
structure RoundedUpper (T : Triangle) (u : ℝ) where
  n : ℕ
  P : Pencil n
  V : Conforming (domain T) P
  F : LDL n
  count : F.count + 2 ≤ n
  lower (z) : z ⬝ᵥ (Matrix.of fun i j => (F.entry i j : ℝ)).mulVec z ≤
    z ⬝ᵥ (u • P.B - P.A).mulVec z

theorem RoundedUpper.sound {T u} (A : RoundedUpper T u) : eigenvalue T 2 ≤ u := by
  let C : Reals A.n A.n := Matrix.of fun i j => (A.F.entry i j : ℝ)
  have hC : Indexed.negIndex C + 2 ≤ A.n := by
    rw [A.F.inertia C (fun _ _ => rfl)]
    exact A.count
  obtain ⟨f,hf,he⟩ := trial_of_inertia C hC
  refine SpecGeo.upper_of_injection (domain T) (A.V.embed.comp f) (A.V.injective.comp hf)
    (by rw [Module.finrank_pi,Fintype.card_fin]; rfl) ?_
  intro x hx
  have hne := (map_ne_zero_iff _ (SpecGeo.Pullback.value_injective (domain T))).mpr
    ((map_ne_zero_iff _ A.V.injective).mpr ((map_ne_zero_iff _ hf).mpr hx))
  change variationalRayleighQuotient (SpecGeo.problem (domain T)) (A.V.embed (f x)) ≤ _
  rw [SpecGeo.Pullback.quotient,div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)),
    A.V.stiffness,A.V.mass]
  have h := (he x).trans (A.lower (f x))
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] at h
  exact h

def Upper.rounded {T u} (A : Upper T u) : RoundedUpper T u where
  n := A.n
  P := A.P
  V := A.V
  F := A.F
  count := by have := A.size; have := A.count; omega
  lower z := by
    rw [show (u • A.P.B - A.P.A) = Matrix.of (fun i j => (A.F.entry i j : ℝ)) from
      Matrix.ext fun i j => A.identity i j]

end TriangleSimplicity.Certificates
