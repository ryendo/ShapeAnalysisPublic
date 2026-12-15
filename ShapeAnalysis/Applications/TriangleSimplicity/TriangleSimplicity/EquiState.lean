import TriangleSimplicity.Helmholtz

/-! The real and imaginary parts as weak Dirichlet eigenfunctions. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

theorem realization (r m n) :
    ∃ u : zeroGraph Ω, valueZero Ω u = vec r m n ∧
      (⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
        (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (mode r m n) x)) ∧
      u ∈ variationalSolutionSpace (SpecGeo.problem Ω) (frequency m n) := by
  obtain ⟨g,hg,e⟩ := real_factor r m n
  obtain ⟨u,hu,hd⟩ := bubble.realization hg
  change ⇑(valueZero Ω u) =ᵐ[Ω.measure] base*g at hu
  change ⇑(gradZero Ω u) =ᵐ[Ω.measure] fun x =>
    (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (base*g) x) at hd
  rw [← e] at hu hd
  obtain ⟨_,d,a,b,c⟩ := equation r m n
  exact ⟨u,Lp.ext (hu.trans (ClosedDomain.agrees Ω (fn r m n) (mode r m n)
    (fun _ => rfl)).symm),hd,weak_of_classical a b (fun x _ => c x) hu hd⟩

def state (r m n) := (realization r m n).choose
theorem value_eq (r m n) : valueZero Ω (state r m n) = vec r m n :=
  (realization r m n).choose_spec.1
theorem grad_eq (r m n) : ⇑(gradZero Ω (state r m n)) =ᵐ[Ω.measure] fun x =>
    (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (mode r m n) x) :=
  (realization r m n).choose_spec.2.1
theorem solution (r m n) : state r m n ∈
    variationalSolutionSpace (SpecGeo.problem Ω) (frequency m n) :=
  (realization r m n).choose_spec.2.2

theorem vec_zero_l (r n) : vec r 0 n = 0 := by
  rw [vec,show fn r 0 n = 0 by ext; simp [fn,mode],map_zero]
theorem vec_zero_r (r m) : vec r m 0 = 0 := by
  rw [vec,show fn r m 0 = 0 by ext; simp [fn,mode],map_zero]
theorem vec_diag (m) : vec true m m = 0 := by
  have h (q : Plane) : (F m m q).im = 0 := by
    have e := congrArg Complex.im (conj_F m m q)
    rw [Complex.conj_im] at e
    linarith
  rw [vec,show fn true m m = 0 by ext x; exact h x,map_zero]

theorem vec_symm (m n) : vec false m n = vec false n m := by
  unfold vec
  congr 1
  ext x
  change (F m n x).re = (F n m x).re
  rw [← conj_F,Complex.conj_re]

theorem vec_skew (m n) : vec true m n = -vec true n m := by
  rw [vec,vec,← map_neg]
  congr 1
  ext x
  change (F m n x).im = -(F n m x).im
  rw [← conj_F,Complex.conj_im]

theorem f₁ : frequency 1 1 = Doublet.ground := by
  norm_num [frequency,Doublet.ground,k]; ring

theorem f₂ : frequency 2 1 = Doublet.level := by
  norm_num [frequency,Doublet.level,k]; ring

theorem f₄ : frequency 2 2 = 64*π^2/3 := by
  norm_num [frequency,k]; ring

theorem classify (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (h : frequency m n < 64*π^2/3) :
    m = 1 ∧ n = 1 ∨ m = 2 ∧ n = 1 ∨ m = 1 ∧ n = 2 := by
  have a : m^2+m*n+n^2 < 12 := by
    rw [← f₄,frequency,frequency] at h
    have e := (mul_lt_mul_iff_right₀ (show 0 < 4*k^2 by unfold k; positivity)).mp h
    norm_num at e
    exact_mod_cast e
  have b : m+n ≤ 3 := by
    by_contra! g
    have t : 4 ≤ m+n := g
    nlinarith [sq_nonneg ((m:ℤ)-n)]
  omega

end TriangleSimplicity.Equi
