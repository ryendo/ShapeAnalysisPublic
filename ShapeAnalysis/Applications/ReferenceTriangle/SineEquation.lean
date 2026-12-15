import ShapeAnalysis.Applications.ReferenceTriangle.SinePairs

/-! Realization and weak equation for every pair of integer frequencies. -/
noncomputable section
open Set Real MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Sine

def frequency (m n : ℕ) := ((m^2+n^2 : ℕ) : ℝ) * k^2

private def dx (m n : ℕ) (x : Plane) :=
  m*k * cos (m * u x) * wave n (v x) - n*k * cos (n * u x) * wave m (v x)

private def dy (m n : ℕ) (x : Plane) :=
  wave n (u x) * (m*k * cos (m * v x)) - wave m (u x) * (n*k * cos (n * v x))

private theorem U (m : ℕ) (x : Plane) :
    HasFDerivAt (fun y => (m:ℝ) * u y) ((m:ℝ) • (k • px)) x :=
  (((px.hasFDerivAt (x := x)).const_add 1).const_mul k).const_mul (m:ℝ)

private theorem V (m : ℕ) (x : Plane) :
    HasFDerivAt (fun y => (m:ℝ) * v y) ((m:ℝ) • -(k • py)) x :=
  ((((py.hasFDerivAt (x := x)).const_add 1).const_mul k).const_sub π).const_mul (m:ℝ)

private theorem deriv (m n : ℕ) (i : Fin 2) (x : Plane) :
    fderiv ℝ (pair m n) x (axis i) = ![dx m n,dy m n] i x := by
  have h := ((U m x).sin.mul (V n x).sin).sub ((U n x).sin.mul (V m x).sin)
  rw [show fderiv ℝ (pair m n) x = _ from h.fderiv]
  fin_cases i <;> simp [dx,dy,wave,px,py,axis] <;> ring

private theorem laplace (m n : ℕ) (x : Plane) :
    fderiv ℝ (dx m n) x (axis 0) + fderiv ℝ (dy m n) x (axis 1) =
      -frequency m n * pair m n x := by
  have hx := (((U m x).cos.const_mul (m*k)).mul (V n x).sin).sub
    (((U n x).cos.const_mul (n*k)).mul (V m x).sin)
  have hy := ((U n x).sin.mul ((V m x).cos.const_mul (m*k))).sub
    ((U m x).sin.mul ((V n x).cos.const_mul (n*k)))
  rw [show fderiv ℝ (dx m n) x = _ from hx.fderiv,
      show fderiv ℝ (dy m n) x = _ from hy.fderiv]
  simp [frequency,pair,wave,px,py,axis]
  ring

theorem realization (m n : ℕ) :
    ∃ w : zeroGraph domain, ⇑(valueZero domain w) =ᵐ[domain.measure] pair m n ∧
      w ∈ variationalSolutionSpace (SpecGeo.problem domain) (frequency m n) := by
  obtain ⟨q,hq,e⟩ := pair_factor m n
  obtain ⟨w,hw,hg⟩ := mode.toBubble.realization hq
  change ⇑(valueZero domain w) =ᵐ[domain.measure] p * q at hw
  change ⇑(gradZero domain w) =ᵐ[domain.measure] fun x =>
    (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (p * q) x) at hg
  rw [← e] at hw hg
  refine ⟨w,hw,weak_of_classical (D := ![dx m n,dy m n]) ?_ (deriv m n)
    (fun x _ => laplace m n x) hw hg⟩
  have a (j : ℕ) : ContDiff ℝ ∞ (fun x => (j:ℝ) * u x) := contDiff_const.mul smooth_u
  have b (j : ℕ) : ContDiff ℝ ∞ (fun x => (j:ℝ) * v x) := contDiff_const.mul smooth_v
  intro i
  fin_cases i
  · exact ((contDiff_const.mul (contDiff_cos.comp (a m))).mul (contDiff_sin.comp (b n))).sub
      ((contDiff_const.mul (contDiff_cos.comp (a n))).mul (contDiff_sin.comp (b m)))
  · exact ((contDiff_sin.comp (a n)).mul (contDiff_const.mul (contDiff_cos.comp (b m)))).sub
      ((contDiff_sin.comp (a m)).mul (contDiff_const.mul (contDiff_cos.comp (b n))))

def state (m n : ℕ) := (realization m n).choose

theorem value_ae (m n : ℕ) :
    ⇑(valueZero domain (state m n)) =ᵐ[domain.measure] pair m n :=
  (realization m n).choose_spec.1

theorem solution (m n : ℕ) :
    state m n ∈ variationalSolutionSpace (SpecGeo.problem domain) (frequency m n) :=
  (realization m n).choose_spec.2

end ShapeAnalysis.FEM.Reference.Sine
