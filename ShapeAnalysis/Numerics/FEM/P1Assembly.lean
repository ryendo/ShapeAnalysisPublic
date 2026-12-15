import ShapeAnalysis.Numerics.FEM.P1Local
import ShapeAnalysis.Numerics.FEM.Rational

/-! Elementwise assembly of the two Gram matrices from the integer incidence
map. Area and gradient scaling cancel in the planar stiffness matrix. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)
open ShapeAnalysis.FEM.Lattice
variable {d : ℕ} {q : Label}

private theorem quarter_normal (k : Option (Fin 3)) (i : Fin 3) :
    (F.quarter k).normal i = (if k = none then (-2:ℝ) else 2) • F.normal i := by
  have h : (F.quarter k).covector i =
      (if k = none then (-2:ℝ) else 2) • F.covector i := by
    have h := (F.quarter k).weight_deriv i 0
    cases k with
    | none =>
      have e := ((F.weight_deriv i 0).const_mul 2).const_sub 1
      exact (h.unique e).trans (neg_smul (2:ℝ) (F.covector i)).symm
    | some j => exact h.unique (((F.weight_deriv i 0).const_mul 2).sub_const _)
  rw [normal,h,map_smul]
  rfl

def stiff (i j : Fin 3) := Triangle.area F.triangle * inner ℝ (F.normal i) (F.normal j)

theorem leaf_stiff (d : ℕ) (j : Fin (4^d)) (a b) :
    (F.leaf d j).stiff a b = F.stiff a b := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    rw [leaf,ih,stiff,stiff,quarter_area,quarter_normal,quarter_normal,
      real_inner_smul_left,real_inner_smul_right]
    split <;> ring

def massScale (d : ℕ) := Triangle.area F.triangle / 4^d / 12

private theorem local_mass (d : ℕ) (j : Fin (4^d)) (a b : Option (Fin 3)) :
    (∫ x, inner ℝ ((F.leaf d j).localFn a x) ((F.leaf d j).localFn b x)
      ∂(F.leaf d j).dom.measure) = F.massScale d * ((entry massUnit a b : ℤ) : ℝ) := by
  cases a <;> cases b <;> simp [localFn,entry,weight_product,
    massScale,leaf_area,massUnit,eq_comm]

private theorem local_stiff (d : ℕ) (j : Fin (4^d)) (a b : Option (Fin 3)) :
    (∫ _ : Plane, inner ℝ ((F.leaf d j).localGrad a) ((F.leaf d j).localGrad b)
      ∂(F.leaf d j).dom.measure) = entry F.stiff a b := by
  rw [integral_const,smul_eq_mul,dom,volume_domain]
  cases a <;> cases b <;> simp only [localGrad,entry,inner_zero_left,inner_zero_right,mul_zero]
  exact F.leaf_stiff _ _ _ _

def basis (hq : Interior d q) := (F.realize_hat hq).choose

theorem basis_value (hq : Interior d q) :
    ⇑(valueZero F.dom (F.basis hq)) =ᵐ[F.dom.measure] (F.roof d q).hat :=
  (F.realize_hat hq).choose_spec.1

theorem basis_grad (hq : Interior d q) :
    ⇑(gradZero F.dom (F.basis hq)) =ᵐ[F.dom.measure] (F.roof d q).grad :=
  (F.realize_hat hq).choose_spec.2

theorem basis_mass {p : Label} (hp : Interior d p) (hq : Interior d q) :
    inner ℝ (valueZero F.dom (F.basis hp)) (valueZero F.dom (F.basis hq)) =
      F.massScale d * ((assemble d massUnit p q : ℤ) : ℝ) := by
  rw [L2.inner_def,(F.grid d).sum_integral (L2.integrable_inner _ _),assemble,
    Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← F.local_mass d j]
  apply integral_congr_ae
  filter_upwards [ae_mono ((F.grid d).le j) (F.basis_value hp),
    ae_mono ((F.grid d).le j) (F.basis_value hq),ae_inside (F.leaf d j).dom] with x ha hb hx
  rw [ha,hb,F.restrict_hat hp j hx,F.restrict_hat hq j hx]

theorem basis_stiff {p : Label} (hp : Interior d p) (hq : Interior d q) :
    inner ℝ (gradZero F.dom (F.basis hp)) (gradZero F.dom (F.basis hq)) =
      assemble d F.stiff p q := by
  rw [L2.inner_def,(F.grid d).sum_integral (L2.integrable_inner _ _),assemble]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← F.local_stiff d j]
  apply integral_congr_ae
  filter_upwards [ae_mono ((F.grid d).le j) (F.basis_grad hp),
    ae_mono ((F.grid d).le j) (F.basis_grad hq),ae_inside (F.leaf d j).dom] with x ha hb hx
  rw [ha,hb,F.restrict_grad hp j hx,F.restrict_grad hq j hx]

end ShapeAnalysis.FEM.Frame
