import TriangleSimplicity.EquiRank

/-! The first four levels with multiplicities. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

abbrev P := SpecGeo.compactProblem Ω
abbrev eig (s : ℝ) := variationalEigenspace (SpecGeo.problem Ω) s

theorem in_eig (r m n) : vec r m n ∈ eig (frequency m n) :=
  ⟨state r m n,solution r m n,value_eq r m n⟩

theorem jump (s : ℝ) : P.countLE s = P.countLT s + Module.finrank ℝ (eig s) :=
  P.band_jump s

theorem rank_pos {s r m n} (e : frequency m n = s) (h : vec r m n ≠ 0) :
    1 ≤ Module.finrank ℝ (eig s) := by
  subst s
  let _ : FiniteDimensional ℝ (eig (frequency m n)) := P.mass_finite _
  exact Module.finrank_pos_iff.mpr
    ⟨⟨⟨_,in_eig r m n⟩,0,fun he => h (congrArg Subtype.val he)⟩⟩

theorem rank_pair : 2 ≤ Module.finrank ℝ (eig Doublet.level) := by
  let _ : FiniteDimensional ℝ (eig Doublet.level) := P.mass_finite _
  have h (r) : vec r 2 1 ∈ eig Doublet.level := f₂ ▸ in_eig r 2 1
  let f : Fin 2 → eig Doublet.level := ![⟨_,h false⟩,⟨_,h true⟩]
  have hl : LinearIndependent ℝ f := by
    apply LinearIndependent.of_comp (eig Doublet.level).subtype
    rw [show (eig Doublet.level).subtype ∘ f = ![vec false 2 1,vec true 2 1] by
      ext i : 1; fin_cases i <;> rfl]
    exact independent
  simpa only [Fintype.card_fin] using hl.fintype_card_le_finrank

theorem monotone {s t : ℝ} (h : s < t) : P.countLE s ≤ P.countLT t := by
  let _ := P.band_finite_lt t
  exact Submodule.finrank_mono (P.band_mono (Iic_subset_Iio.mpr h))

theorem levels :
    eigenvalue E 1 = Doublet.ground ∧ eigenvalue E 2 = Doublet.level ∧
    eigenvalue E 3 = Doublet.level ∧ eigenvalue E 4 = 64*π^2/3 ∧
    Module.finrank ℝ (eig Doublet.level) = 2 := by
  obtain ⟨_,hg,hl,hu,hv⟩ := Doublet.levels
  have a := monotone (show Doublet.ground < Doublet.level by linarith)
  have b := monotone (show Doublet.level < 64*π^2/3 by linarith)
  have c : ¬ 4 ≤ P.countLT (64*π^2/3) :=
    fun h => fourth.not_gt ((P.level_lt_iff ⟨4, SpecGeo.valid Ω 4⟩ _).mpr h)
  have d := rank_pos f₁ base_ne
  have e := rank_pair
  have f := rank_pos f₄ fourth_ne
  have u := jump Doublet.ground
  have v := jump Doublet.level
  have w := jump (64*π^2/3)
  have iff (i : SpectralIndex) (s) : eigenvalue E i = s ↔
      P.countLT s < i.val ∧ i.val ≤ P.countLE s :=
    P.level_eq_iff ⟨i,SpecGeo.valid Ω i⟩ s
  rw [iff,iff,iff,iff]
  change (P.countLT Doublet.ground < 1 ∧ 1 ≤ P.countLE Doublet.ground) ∧
    (P.countLT Doublet.level < 2 ∧ 2 ≤ P.countLE Doublet.level) ∧
    (P.countLT Doublet.level < 3 ∧ 3 ≤ P.countLE Doublet.level) ∧
    (P.countLT (64*π^2/3) < 4 ∧ 4 ≤ P.countLE (64*π^2/3)) ∧ _
  omega

end TriangleSimplicity.Equi
