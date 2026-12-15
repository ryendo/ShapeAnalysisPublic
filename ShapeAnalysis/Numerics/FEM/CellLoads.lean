import ShapeAnalysis.Numerics.FEM.MeshData

/-! Canonical load coordinates and their diagonal Gram matrix on a planar partition. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Matrix
namespace ShapeAnalysis.FEM.Cells

variable {Ω : EuclideanDomain 2} {m : ℕ} (S : Cells Ω m)

theorem off_cell {i j} (h : i ≠ j) :
    ∀ᵐ x ∂(S.cell i).measure, x ∉ ((S.cell j).carrier : Set Plane) := by
  let U := ((S.cell j).carrier : Set Plane)
  have hu : MeasurableSet U := (S.cell j).carrier.isOpen.measurableSet
  let v := fun k => (S.cell k).measure U
  have he : v j = volume U := by
    unfold v U EuclideanDomain.measure
    rw [Measure.restrict_apply hu,inter_self]
  have hf : v j ≠ ⊤ := measure_ne_top _ _
  have hb : ∑ k, v k ≤ v j := by
    have h0 : Ω.measure U ≤ volume U := Measure.restrict_le_self U
    rw [S.split,Measure.sum_apply _ hu,tsum_fintype,← he] at h0
    exact h0
  rw [← Finset.add_sum_erase _ v (Finset.mem_univ j)] at hb
  have hz : ∑ k ∈ Finset.univ.erase j, v k ≤ 0 :=
    (ENNReal.add_le_add_iff_left hf).mp (by rw [add_zero]; exact hb)
  have hi : v i ≤ 0 := (Finset.single_le_sum (f := v) (fun _ _ => zero_le)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).trans hz
  rw [ae_iff]
  simpa using (show (S.cell i).measure U = 0 from le_antisymm hi (zero_le))

def basis (i : Fin m) : EuclideanL2 Ω :=
  indicatorConstLp 2 (S.cell i).carrier.isOpen.measurableSet (measure_ne_top _ _) (1:ℝ)

def load : (Fin m → ℝ) →ₗ[ℝ] EuclideanL2 Ω :=
  ∑ i, (LinearMap.toSpanSingleton ℝ _ (S.basis i)).comp (LinearMap.proj i)

theorem load_apply (z) : S.load z = ∑ i, z i • S.basis i := by
  rw [load,LinearMap.sum_apply]
  rfl

theorem represents : S.Represents S.load := by
  intro z i
  have h (j) : ⇑(z j • S.basis j) =ᵐ[(S.cell i).measure]
      fun _ => if i = j then z i else 0 := by
    have he : ⇑(S.basis j) =ᵐ[Ω.measure]
        ((S.cell j).carrier : Set Plane).indicator (fun _ => (1:ℝ)) :=
      indicatorConstLp_coeFn
    have he' := ae_mono (S.le i) ((Lp.coeFn_smul (z j) (S.basis j)).and he)
    by_cases hij : i = j
    · subst j
      filter_upwards [he',ae_inside (S.cell i)] with x hx hi
      rw [hx.1,Pi.smul_apply,hx.2,indicator_of_mem hi,smul_eq_mul,mul_one,if_pos rfl]
    filter_upwards [he',S.off_cell hij] with x hx hi
    rw [hx.1,Pi.smul_apply,hx.2,indicator_of_notMem hi,smul_zero,if_neg hij]
  rw [S.load_apply]
  filter_upwards [ae_mono (S.le i) (Lp.coeFn_finsetSum Finset.univ (fun j => z j • S.basis j)),
    ae_all_iff.mpr h] with x hx hy
  rw [hx]
  simp [Finset.sum_apply,hy]

def mass : Intval2Lean.Reals m m := diagonal fun i => (S.cell i).measure.real univ

theorem load_mass (z : Fin m → ℝ) : ‖S.load z‖^2 = z ⬝ᵥ S.mass.mulVec z := by
  have hi : Integrable (fun x => ‖S.load z x‖^2) Ω.measure :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (S.load z)) (by decide)
  rw [norm_L2_sq _ (Filter.EventuallyEq.refl _ _),S.sum_integral hi,mass,dotProduct]
  simp only [mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  trans ∫ _ : Plane, z i ^ 2 ∂(S.cell i).measure
  · apply integral_congr_ae
    filter_upwards [S.represents z i] with x hx
    rw [hx,Real.norm_eq_abs,sq_abs]
  rw [integral_const,smul_eq_mul]
  ring

theorem mass_pos : S.mass.PosDef := Matrix.PosDef.diagonal fun i => Cell.volume_pos (S.cell i)

theorem approximation {h : ℝ} (hd : S.Width h) (w : zeroGraph Ω) :
    ∃ z, ‖valueZero _ w - S.load z‖^2 ≤ h^2 * ‖gradZero _ w‖^2 :=
  S.data hd S.represents w

end ShapeAnalysis.FEM.Cells
