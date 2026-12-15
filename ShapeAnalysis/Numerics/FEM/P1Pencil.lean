import ShapeAnalysis.Numerics.FEM.P1Assembly
import ShapeAnalysis.Certificates.GridCertificate

/-! A conforming piecewise linear pencil for any numbering of interior nodes. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)
open ShapeAnalysis.FEM.Lattice
variable {d : ℕ} {q : Label}

open Matrix Intval2Lean
variable {n : ℕ} (E : Numbering d n)

def interpolate : (Fin n → ℝ) →ₗ[ℝ] zeroGraph F.dom :=
  ∑ i, (LinearMap.toSpanSingleton ℝ _ (F.basis (E.interior i))).comp (LinearMap.proj i)

theorem interpolate_apply (z) : F.interpolate E z = ∑ i, z i • F.basis (E.interior i) := by
  rw [interpolate,LinearMap.sum_apply]
  rfl

def p1Fn (z : Fin n → ℝ) (x : Plane) := ∑ i, z i * (F.roof d (E.node i)).hat x

theorem p1_cont (z) : Continuous (F.p1Fn E z) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (Roof.hat_cont _)

theorem p1_nodal (z) (i) : F.p1Fn E z (F.location d (E.node i)) = z i := by
  simp [p1Fn,F.nodal (E.interior i),E.injective.eq_iff]

theorem p1_ae (z) :
    ⇑(valueZero _ (F.interpolate E z)) =ᵐ[F.dom.measure] F.p1Fn E z := by
  rw [interpolate_apply,map_sum]
  simp only [map_smul]
  let f := fun i => z i • valueZero F.dom (F.basis (E.interior i))
  have h (i) : ⇑(f i) =ᵐ[F.dom.measure] fun x => z i * (F.roof d (E.node i)).hat x := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [F.basis_value (E.interior i)] with x hx
    exact congrArg (z i * ·) hx
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f,ae_all_iff.mpr h] with x hx hy
  change (∑ i, f i) x = _
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hy i

/-- Point evaluations are applied to the continuous representative only. -/
theorem p1_independent :
    LinearIndependent ℝ (fun i => valueZero F.dom (F.basis (E.interior i))) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  have h := F.p1_ae E z
  rw [interpolate_apply,map_sum] at h
  simp only [map_smul,hz] at h
  have he : F.p1Fn E z =ᵐ[F.dom.measure] (fun _ => 0) :=
    h.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have ha := Measure.eqOn_open_of_ae_eq (μ := volume) he (Triangle.region_open F.triangle)
    (F.p1_cont E z).continuousOn continuousOn_const (F.location_mem (E.interior i))
  exact (F.p1_nodal E z i).symm.trans ha

def stiffnessMatrix : Reals n n := fun i j =>
  assemble d F.stiff (E.node i) (E.node j)

def massMatrix : Reals n n := fun i j =>
  F.massScale d * ((assemble d massUnit (E.node i) (E.node j) : ℤ) : ℝ)

theorem stiffness_gram : F.stiffnessMatrix E = Matrix.gram ℝ
    (fun i => gradZero _ (F.basis (E.interior i))) :=
  Matrix.ext fun i j => (F.basis_stiff (E.interior i) (E.interior j)).symm

theorem mass_gram : F.massMatrix E = Matrix.gram ℝ
    (fun i => valueZero _ (F.basis (E.interior i))) :=
  Matrix.ext fun i j => (F.basis_mass (E.interior i) (E.interior j)).symm

def p1Pencil : Verified.Pencil n where
  A := F.stiffnessMatrix E
  B := F.massMatrix E
  symmetric := by rw [stiffness_gram]; exact isHermitian_gram _ _
  mass := by rw [mass_gram]; exact posDef_gram_of_linearIndependent (F.p1_independent E)

theorem stiffness_pos : (F.p1Pencil E).A.PosDef := by
  change (F.stiffnessMatrix E).PosDef
  rw [stiffness_gram]
  apply posDef_gram_of_linearIndependent
  exact (LinearIndependent.of_comp (valueZero F.dom).toLinearMap
    (F.p1_independent E)).map' (gradZero F.dom).toLinearMap
      (LinearMap.ker_eq_bot.mpr (SpecGeo.grad_injective _))

/-- The assembled matrices represent the weak energy and the L² mass on
the original domain. Both are available to the verified inertia API. -/
def p1 : Verified.Conforming F.dom (F.p1Pencil E) where
  embed := F.interpolate E
  stiffness z := by
    change _ = z ⬝ᵥ (F.stiffnessMatrix E).mulVec z
    rw [interpolate_apply,map_sum,stiffness_gram,← star_trivial z,
      star_dotProduct_gram_mulVec]
    simp only [star_trivial,map_smul,real_inner_self_eq_norm_sq]
  mass z := by
    change _ = z ⬝ᵥ (F.massMatrix E).mulVec z
    rw [interpolate_apply,map_sum,mass_gram,← star_trivial z,star_dotProduct_gram_mulVec]
    simp only [star_trivial,map_smul,real_inner_self_eq_norm_sq]

end ShapeAnalysis.FEM.Frame
