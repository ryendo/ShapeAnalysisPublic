import ShapeAnalysis.Numerics.FEM.Fan
import ShapeAnalysis.Numerics.FEM.Projection

/-! A one-degree-of-freedom conforming pencil and its endpoint certificates. -/
noncomputable section
open Matrix SpectralGeometry SpectralGeometry.Sobolev Intval2Lean
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

def pencil : Verified.Pencil 1 where
  A := diagonal fun _ => F.density * Triangle.area F.triangle
  B := diagonal fun _ => Triangle.area F.triangle / 6
  symmetric := by rw [IsHermitian]; simp
  mass := PosDef.diagonal (fun _ => div_pos (Triangle.area_pos _) (by norm_num))

theorem conforming_with_shape (center : ∀ i, F.weight i 0 = 1/3) :
    ∃ V : Verified.Conforming (Triangle.domain F.triangle) F.pencil,
      ∀ y, ⇑(valueZero _ (V.embed y)) =ᵐ[(Triangle.domain F.triangle).measure]
        fun x => y 0 * F.height x := by
  obtain ⟨u, hu, hv, hg⟩ := F.assembly center
  let e : (Fin 1 → ℝ) →ₗ[ℝ] zeroGraph (Triangle.domain F.triangle) :=
    (LinearMap.toSpanSingleton ℝ _ u).comp (LinearMap.proj 0)
  refine ⟨⟨e, ?_, ?_⟩, ?_⟩
  · intro x
    change ‖gradZero _ (x 0 • u)‖^2 = _
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hg]
    simp [pencil, dotProduct, Matrix.mulVec_diagonal]
    ring
  · intro x
    change ‖valueZero _ (x 0 • u)‖^2 = _
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv]
    simp [pencil, dotProduct, Matrix.mulVec_diagonal]
    ring
  · intro y
    change ⇑(valueZero _ (y 0 • u)) =ᵐ[_] _
    rw [map_smul]
    filter_upwards [hu, MeasureTheory.Lp.coeFn_smul (y 0) (valueZero _ u)] with x hx hy
    rw [hy, Pi.smul_apply, hx, smul_eq_mul]

theorem conforming (center : ∀ i, F.weight i 0 = 1/3) :
    Nonempty (Verified.Conforming (Triangle.domain F.triangle) F.pencil) :=
  (F.conforming_with_shape center).nonempty

theorem pencil_eq : F.pencil.A = F.quotient • F.pencil.B := by
  ext i j
  have h : i = j := Subsingleton.elim _ _
  subst j
  simp [pencil, quotient]
  ring

theorem counts :
    Indexed.negIndex (F.pencil.A - F.quotient • F.pencil.B) = 0 ∧
      Indexed.negIndex (F.quotient • F.pencil.B - F.pencil.A) = 0 := by
  have hz := Indexed.neg_diagonal (fun _ : Fin 1 => (0:ℝ))
  simp at hz
  rw [F.pencil_eq, sub_self, hz]
  exact ⟨rfl,rfl⟩

theorem upper (center : ∀ i, F.weight i 0 = 1/3) :
    Triangle.eigenvalue F.triangle 1 ≤ F.quotient := by
  obtain ⟨V⟩ := F.conforming center
  exact V.upper 0 _ (F.counts.2.le.trans (Nat.zero_le _))

/-- A global Poincaré bound is also valid on the projection residuals. -/
theorem certified {q : ℚ} (hq : F.quotient = (q : ℝ))
    (center : ∀ i, F.weight i 0 = 1/3) {C : ℝ}
    (hC : ∀ w : zeroGraph (Triangle.domain F.triangle),
      ‖valueZero _ w‖ ≤ C * ‖gradZero _ w‖) :
    Indexed.RankedEigenvalue F.pencil.A F.pencil.B 0 ⟨q,q⟩ ∧
      Triangle.eigenvalue F.triangle 1 ∈ Set.Icc ((q:ℝ) / (1 + (q:ℝ)*C^2)) (q:ℝ) := by
  obtain ⟨V⟩ := F.conforming center
  have h0 := ((Triangle.eigenvalue_pos F.triangle 1).trans_le (F.upper center)).le
  obtain ⟨hl, hu⟩ := F.counts
  rw [hq] at hl hu h0
  refine ⟨Indexed.ranked_of_inertia F.pencil.symmetric F.pencil.mass 0 ⟨q,q⟩ hl.le hu.le,
    V.enclosure (C := C) (fun w _ => hC w) 0 ⟨q,q⟩ h0 hl.le hu.le⟩

end ShapeAnalysis.FEM.Frame
