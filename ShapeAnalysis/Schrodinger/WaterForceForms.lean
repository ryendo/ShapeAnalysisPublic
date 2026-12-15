import ShapeAnalysis.Schrodinger.WaterGap
import ShapeAnalysis.Schrodinger.WaterFieldContinuity

/-! A field comparison from a common form domain. Finite displacements
are bounded on the entire domain by density. Only after polarization
do we differentiate, and only on the original trial states. -/
noncomputable section
open Set Filter ShapeAnalysis.Schrodinger.Dilation
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water

abbrev State := {u : Wave 10 // Trial spin u}
def electronicPart (x : Space) (u : State) :=
  energy (system x) u.val - (system x).repulsion

private theorem stretch_dist (x : Space) (r s : ℝ) :
    displacement (system (stretchOH x r)) (system (stretchOH x s)) = |r-s| := by
  rw [displacement,Fin.sum_univ_three,stretch_pos,stretch_pos,← sub_smul,
    norm_smul,dir_norm,Real.norm_eq_abs]
  have h0 : (system (stretchOH x r)).pos 0 = (system (stretchOH x s)).pos 0 := rfl
  have h1 : (system (stretchOH x r)).pos 1 = (system (stretchOH x s)).pos 1 := rfl
  rw [h0,h1,sub_self,sub_self,norm_zero]
  change _ + _ + 1 * _ = _
  ring

theorem electronic_part_move (x : Space) (u : State) (r s : ℝ) :
    |electronicPart (stretchOH x r) u - electronicPart (stretchOH x s) u| ≤
      |r-s| * (8*T u.val) := by
  have h := potential_move (stretchOH x s) (stretchOH x r) u.property
  have k := potential_move (stretchOH x r) (stretchOH x s) u.property
  rw [stretch_dist,abs_sub_comm s] at h
  rw [stretch_dist] at k
  unfold W at h k
  unfold electronicPart
  rw [abs_le]
  constructor <;> linarith only [h,k]

theorem electronic_part_deriv {x : Space} (hx : x ∈ shapes) (u : State) :
    HasDerivAt (fun r => electronicPart (stretchOH x r) u)
      ((response x u.val + 8)/(x 1)^2) (x 1) := by
  rw [show (response x u.val + 8)/(x 1)^2 =
      (response x u.val - push x)/(x 1)^2 - (-(8+push x)/(x 1)^2) by ring]
  exact (energy_deriv hx u.property).sub (repulsion_deriv hx)

namespace Realization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : Space} (P : Realization x E) {K : ℝ}

/-- The electronic energy at a displaced geometry is represented in
the same coordinates. No differentiability of the form is required. -/
def Carries (y : Space) : Prop :=
  ∃ A : E →L[ℝ] E →L[ℝ] ℝ, (∀ z w, A z w = A w z) ∧
    ∀ u : State, A (P.embed u) (P.embed u) = electronicPart y u

theorem carries_of_common {y : Space} (Q : Realization y E) (h : Q.embed = P.embed) :
    P.Carries y := by
  refine ⟨Q.a - (system y).repulsion • P.m,?_,?_⟩
  · intro z w
    simp only [sub_apply,smul_apply,smul_eq_mul]
    rw [Q.a_symm z w,P.m_symm z w]
  intro u
  simp [← h,Q.energy_eq,show P.m (Q.embed u) (Q.embed u) = 1 by rw [h,P.unit],
    electronicPart]

/-- Eight times kinetic energy versus the squared form norm. -/
def KineticBound (K : ℝ) : Prop := 0 ≤ K ∧ ∀ u : State, 8*T u.val ≤ K * ‖P.embed u‖^2

theorem kinetic_bound (hx : x ∈ shapes) :
    P.KineticBound (16*‖P.a + (690:ℝ) • P.m‖) := by
  refine ⟨by positivity,?_⟩
  intro u
  have h := (P.a + (690:ℝ) • P.m).le_opNorm₂ (P.embed u) (P.embed u)
  rw [Real.norm_eq_abs] at h
  have h' := (le_abs_self _).trans h
  simp only [add_apply,smul_apply,smul_eq_mul,
    P.unit,P.energy_eq] at h'
  have ht := virial_error hx u.property
  linarith only [ht,Real.sq_sqrt (T_nonneg u.val),
    Real.sq_sqrt (neg_nonneg.mpr optimum_spec.2.2),screened_optimum.1,h',
    sq_nonneg (Real.sqrt (T u.val)-2*Real.sqrt (-optimum))]

theorem extend_diagonal (A : E →L[ℝ] E →L[ℝ] ℝ) (L : ℝ)
    (h : ∀ u : State, |A (P.embed u) (P.embed u)| ≤ L * ‖P.embed u‖^2) (z : E) :
    |A z z| ≤ L * ‖z‖^2 := by
  by_cases hz : z = 0
  · simp [hz]
  have hm := P.mpos z hz
  let r := (Real.sqrt (P.m z z))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hu : P.m (r • z) (r • z) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,← sq]
    unfold r
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  have hf : IsClosed {v | |A v v| ≤ L * ‖v‖^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hs : |A (r • z) (r • z)| ≤ L * ‖r • z‖^2 :=
    closure_minimal (by rintro _ ⟨u,rfl⟩; exact h u) hf (P.dense _ hu)
  simp only [map_smul,smul_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_of_pos hr] at hs
  apply le_of_mul_le_mul_left _ (mul_pos hr hr)
  linarith only [hs]

/-- Polarization after rescaling the arguments gives constant one. -/
theorem off_diagonal (A : E →L[ℝ] E →L[ℝ] ℝ) (sym : ∀ z w, A z w = A w z)
    {L : ℝ} (h : ∀ z, |A z z| ≤ L*‖z‖^2) (z w : E) :
    |A z w| ≤ L*‖z‖*‖w‖ := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  have p := norm_pos_iff.mpr hz
  have q := norm_pos_iff.mpr hw
  let a := ‖w‖ • z
  let b := ‖z‖ • w
  have ht := (abs_sub (A (a+b) (a+b)) (A (a-b) (a-b))).trans (add_le_add (h _) (h _))
  have eq : A (a+b) (a+b) - A (a-b) (a-b) = 4*‖z‖*‖w‖*A z w := by
    simp [a,b,map_add,map_sub,map_smul,sym w z]
    ring
  rw [eq,abs_mul,abs_of_pos (by positivity : 0 < 4*‖z‖*‖w‖),← mul_add,
    parallelogram_law_with_norm ℝ a b] at ht
  simp only [a,b,norm_smul,Real.norm_eq_abs,abs_norm] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*‖z‖*‖w‖)
  linarith only [ht]

end Realization
end ShapeAnalysis.Schrodinger.Water
