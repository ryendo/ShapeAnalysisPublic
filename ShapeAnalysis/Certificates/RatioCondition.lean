import ShapeAnalysis.Inverse.RatioEstimate

/-! An interval test for the inverse norm, from the maximum norm to the Euclidean norm. -/
noncomputable section
open Intval2Lean
namespace ShapeAnalysis.Triangle
open FEM

private theorem component_bound {a b x y A B M : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |a*x-b*y| ≤ (A+B)*M := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb))

private theorem inverse_bound {v : Plane} {p q a b c d A B C D l K M : ℝ}
    (hp : p = a*v 0 + b*v 1) (hq : q = c*v 0 + d*v 1)
    (h₁ : |p| ≤ M) (h₂ : |q| ≤ M)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (hl : 0 < l) (he : l ≤ |a*d-b*c|) (hk : 0 < K)
    (hn : (D+B)^2+(A+C)^2 ≤ (K*l)^2) :
    ‖v‖ ≤ K*M := by
  have hm := (abs_nonneg _).trans h₁
  have h₀ := component_bound hd hb h₁ h₂
  have h₁' := component_bound ha hc h₂ h₁
  rw [show d*p-b*q = (a*d-b*c)*v 0 by rw [hp,hq]; ring,abs_mul] at h₀
  rw [show a*q-c*p = (a*d-b*c)*v 1 by rw [hp,hq]; ring,abs_mul] at h₁'
  have h0 := pow_le_pow_left₀ (mul_nonneg hl.le (abs_nonneg _))
    ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans h₀) 2
  have h1 := pow_le_pow_left₀ (mul_nonneg hl.le (abs_nonneg _))
    ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans h₁') 2
  apply le_of_mul_le_mul_left _ hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [h0,h1,mul_le_mul_of_nonneg_right hn (sq_nonneg M)]

namespace Reading

/-- The determinant lower bound uses the distance of its enclosure from zero.
The rows of the adjugate act on observations with the maximum norm. -/
def InverseOK (p q r : Reading) (J : Box) (K : ℚ) : Prop :=
  0 < p.value.lo ∧ 0 < q.value.lo ∧ 0 < r.value.lo ∧ 0 < J.mig ∧ 0 < K ∧
    ((row p r 1).mag + (row p q 1).mag)^2 + ((row p q 0).mag + (row p r 0).mag)^2 ≤
      (K*J.mig)^2

instance (p q r : Reading) (J : Box) (K : ℚ) : Decidable (InverseOK p q r J K) := by
  unfold InverseOK
  infer_instance

private theorem magnitude {x : ℝ} {s : Box} (h : s.Holds x) :
    (s.mig : ℝ) ≤ |x| ∧ |x| ≤ (s.mag : ℝ) :=
  Box.absolute (s := ⟨s.mig,s.mag⟩) h ⟨le_rfl,le_rfl⟩

theorem inverse_norm {T : Triangle} {p q r : Reading} {J : Box} {K : ℚ}
    (hp : p.Holds T 1) (hq : q.Holds T 2) (hr : r.Holds T 3)
    (hd : J.Holds T.logRatioDet) (h : InverseOK p q r J K) (v : Plane) :
    ‖v‖ ≤ (K:ℝ)*‖T.logLinear v‖ := by
  obtain ⟨h₁,h₂,h₃,hl,hK,hn⟩ := h
  have x := row_holds hp hq h₁ h₂
  have y := row_holds hp hr h₁ h₃
  have e (k) : (T.levelRate k - T.levelRate 1) v =
      T.relative k 0 * v 0 + T.relative k 1 * v 1 := by
    calc
      _ = (T.levelRate k - T.levelRate 1) (v 0 • axis 0 + v 1 • axis 1) :=
        DFunLike.congr_arg _ (FEM.split v)
      _ = _ := by
        simp only [map_add,map_smul,sub_apply,smul_eq_mul,levelRate_axis,relative]
        ring
  have hm : |(T.logLinear v).1| ≤ ‖T.logLinear v‖ ∧
      |(T.logLinear v).2| ≤ ‖T.logLinear v‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  exact inverse_bound (K := (K:ℝ)) (l := (J.mig:ℝ)) (e 2) (e 3) hm.1 hm.2
    (magnitude (x 0)).2 (magnitude (x 1)).2 (magnitude (y 0)).2 (magnitude (y 1)).2
    (by exact_mod_cast hl) (magnitude hd).1 (by exact_mod_cast hK) (by exact_mod_cast hn)

end Reading
end ShapeAnalysis.Triangle
