import ShapeAnalysis.Schrodinger.Crossing

/-! Block elimination at a trial energy. Each diagonal block already
includes the shift by that energy. The complementary inverse is verified
on both sides. The coupling need not vanish. -/
noncomputable section
open Metric Set
namespace ShapeAnalysis.Schrodinger
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Blocks (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  A : E →L[ℝ] E
  B : F →L[ℝ] E
  C : E →L[ℝ] F
  D : F →L[ℝ] F

namespace Blocks
variable (P : Blocks E F) (R : F →L[ℝ] F)

def full (u : E × F) := (P.A u.1 + P.B u.2, P.C u.1 + P.D u.2)
def effective (x : E) := P.A x - P.B (R (P.C x))

def lift : E →ₗ[ℝ] E × F :=
  (LinearMap.id : E →ₗ[ℝ] E).prod (-(R.toLinearMap.comp P.C.toLinearMap))

theorem injective : Function.Injective (P.lift R) := by
  intro x y he
  exact congrArg Prod.fst he

theorem kernel_iff (left : Function.LeftInverse R P.D) (right : Function.RightInverse R P.D)
    (u : E × F) :
    P.full u = 0 ↔ P.effective R u.1 = 0 ∧ u = P.lift R u.1 := by
  obtain ⟨x,y⟩ := u
  change (P.A x + P.B y, P.C x + P.D y) = ((0:E),(0:F)) ↔
    P.A x - P.B (R (P.C x)) = 0 ∧ (x,y) = (x,-R (P.C x))
  simp only [Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨h1,h2⟩
    have h : y = -R (P.C x) := by
      have e := congrArg R h2
      rw [map_add,left y,map_zero] at e
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
    rw [h,map_neg,← sub_eq_add_neg] at h1
    exact ⟨h1,h⟩
  · rintro ⟨h,rfl⟩
    simp [map_neg,right _,← sub_eq_add_neg,h]

/-- The inverse and coupling bounds control the error before diagonalization. -/
theorem correction (x : E) :
    ‖P.effective R x - P.A x‖ ≤ ‖P.B‖ * (‖R‖ * (‖P.C‖ * ‖x‖)) := by
  rw [effective,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (P.B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (P.C.le_opNorm _) (norm_nonneg _)))
    (norm_nonneg _))

/-- The trial energy must be selected so that the effective block has zero trace.
The conclusion identifies the entire kernel of the shifted full operator. -/
theorem crossing (P : ℂ → Blocks ℂ F) (R : ℂ → F →L[ℝ] F) (f : ℂ → ℂ)
    (left : ∀ z ∈ closedBall (0:ℂ) 1, Function.LeftInverse (R z) (P z).D)
    (right : ∀ z ∈ closedBall (0:ℂ) 1, Function.RightInverse (R z) (P z).D)
    (reduced : ∀ z ∈ closedBall (0:ℂ) 1, ∀ x, (P z).effective (R z) x = Crossing.H 0 (f z) x)
    (hc : ContinuousOn f (closedBall 0 1))
    (err : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(P z).A 1 - z‖ + ‖(P z).B‖ * (‖R z‖ * ‖(P z).C‖) < 1) :
    ∃ z ∈ ball (0:ℂ) 1, ∃ L : ℂ →ₗ[ℝ] ℂ × F, Function.Injective L ∧
      ∀ u, (P z).full u = 0 ↔ u ∈ Set.range L := by
  have hn (z : ℂ) (hz : ‖z‖ = 1) : ‖f z - z‖ < 1 := by
    have hd : z ∈ closedBall (0:ℂ) 1 := by simp [hz]
    have he := (P z).correction (R z) 1
    rw [reduced z hd] at he
    simp [Crossing.H] at he
    exact (norm_sub_le_norm_sub_add_norm_sub (f z) ((P z).A 1) z).trans_lt
      (by linarith [err z hz])
  obtain ⟨z,hz,he⟩ := Crossing.detect (fun _ => 0) hc hn
  have hd := ball_subset_closedBall hz
  have hzero := (Crossing.levels 0 (f z)).2.mp he
  refine ⟨z,hz,(P z).lift (R z),(P z).injective (R z),fun u => ?_⟩
  rw [(P z).kernel_iff (R z) (left z hd) (right z hd)]
  constructor
  · exact fun h => ⟨u.1,h.2.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨by rw [reduced z hd]; simp [Crossing.H,hzero],rfl⟩

end Blocks
end ShapeAnalysis.Schrodinger
