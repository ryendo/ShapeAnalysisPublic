import TriangleSimplicity.EquiState

/-! A sharp lower estimate off the three lowest real modes. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open Collapse

theorem outside {r m n} {l : ℝ} (h : l < frequency m n)
    {v} (hv : v ∈ (SpecGeo.compactProblem Ω).massBand l) :
    inner ℝ v (vec r m n) = 0 := by
  obtain ⟨x,hx,rfl⟩ := hv
  rw [real_inner_comm,← value_eq]
  let T := (innerₗ _ (valueZero Ω (state r m n))).comp (valueZero Ω).toLinearMap
  have hT : (SpecGeo.compactProblem Ω).spectralBand (Iic l) ≤ LinearMap.ker T := by
    refine iSup_le fun t y hy => ?_
    exact (SpecGeo.compactProblem Ω).mass_orthogonal
      (ne_of_gt (lt_of_le_of_lt (show t.val ≤ l from t.property) h)) (solution r m n) hy
  exact hT hx

theorem bound (u : V E) (L : ℝ)
    (h : ∀ r m n, frequency m n < L → inner ℝ (valueZero Ω u) (vec r m n) = 0) :
    L * mass u ≤ energy u := by
  by_contra! he
  have hp := Doublet.mass_pos (u := u) (by
    intro h0; rw [h0] at he; simp [mass,energy] at he)
  let l := energy u / mass u
  have hl : l < L := (div_lt_iff₀ hp).mpr he
  let P := SpecGeo.compactProblem Ω
  let H := P.massBand l
  let _ : FiniteDimensional ℝ H := P.massBand_finite l
  let v := valueZero Ω u
  have hz : H.starProjection v = 0 := by
    apply total
    intro r m n
    rcases le_or_gt (frequency m n) l with a|a
    · have hv : vec r m n ∈ H :=
        ⟨state r m n,P.solution_le_band (s := Iic l) a (solution r m n),value_eq r m n⟩
      have hv' := (H.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal v) _ hv
      rw [inner_sub_left,sub_eq_zero] at hv'
      exact hv'.symm.trans (h r m n (a.trans_lt hl))
    · exact outside a (H.orthogonalProjectionOnto v).property
  have ho : v ∈ Hᗮ := by
    have hx : v - H.starProjection v ∈ Hᗮ := Submodule.sub_starProjection_mem_orthogonal v
    rwa [hz,sub_zero] at hx
  obtain ⟨b,hb,hg⟩ := P.complement_gap l
  have hb' : energy u < b * mass u := (div_lt_iff₀ hp).mp hb
  apply hb'.not_ge
  rw [energy,← real_inner_self_eq_norm_sq]
  exact hg u ho

theorem complement (u : V E)
    (hg : inner ℝ (valueZero Ω u) (vec false 1 1) = 0)
    (ha : inner ℝ (valueZero Ω u) (vec false 2 1) = 0)
    (hb : inner ℝ (valueZero Ω u) (vec true 2 1) = 0) :
    (64*π^2/3)*mass u ≤ energy u := by
  apply bound
  intro r m n he
  by_cases hm : m = 0
  · rw [hm,vec_zero_l,inner_zero_right]
  by_cases hn : n = 0
  · rw [hn,vec_zero_r,inner_zero_right]
  rcases classify m n hm hn he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases r
    · exact hg
    rw [vec_diag,inner_zero_right]
  · cases r
    · exact ha
    exact hb
  cases r
  · rw [vec_symm]; exact ha
  rw [vec_skew,inner_neg_right,hb,neg_zero]

def test (r m n) := (innerₗ _ (vec r m n)).comp (valueZero Ω).toLinearMap

theorem fourth : 64*π^2/3 ≤ eigenvalue E 4 := by
  refine Doublet.lower_kernel (((test false 1 1).prod (test false 2 1)).prod
    (test true 2 1)) ?_ ?_
  · simp only [Module.finrank_prod,Module.finrank_self]
    exact (by decide : 1+1+1 < (4 : SpectralIndex).val)
  intro u hu
  apply complement <;> rw [real_inner_comm]
  · exact congrArg (fun p => p.1.1) hu
  · exact congrArg (fun p => p.1.2) hu
  · exact congrArg Prod.snd hu

end TriangleSimplicity.Equi
