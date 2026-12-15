import ShapeAnalysis.Certificates.TriangleP1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! A strip comparison on the physical triangle by the logarithmic derivative
of the positive sine mode. The vector field may blow up on the boundary. -/
open SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
noncomputable section
namespace ShapeAnalysis.FEM
namespace Frame
variable (F : Frame)

def logSine (x : ℝ) := π * cos (π*x) / sin (π*x)

private theorem logSine_deriv {x : ℝ} (h : sin (π*x) ≠ 0) :
    HasDerivAt logSine (-π^2 - logSine x ^ 2) x := by
  have ht := (hasDerivAt_id' x).const_mul π
  have he := (ht.cos.const_mul π).div ht.sin h
  convert! he using 1
  simp only [logSine]
  field_simp

theorem positive_sine (a : Fin 3) {x : Plane} (hx : x ∈ Triangle.region F.triangle) :
    0 < sin (π * F.weight a x) := by
  have hw := F.mem_region.mp hx
  have ht := F.total x
  rw [Fin.sum_univ_three] at ht
  have hu : F.weight a x < 1 := by
    fin_cases a <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> linarith [hw 0, hw 1, hw 2]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hw a))
    (mul_lt_of_lt_one_right Real.pi_pos hu)

def sineFlux (a : Fin 3) (i : Fin 2) : Flux (Triangle.domain F.triangle) (axis i) where
  field x := logSine (F.weight a x) * F.covector a (axis i)
  diff x := (-π^2 - logSine (F.weight a x)^2) * (F.covector a (axis i))^2
  smooth x hx := by
    have hc : ContDiff ℝ ∞ (fun z => π * F.weight a z) := by
      have hw : ContDiff ℝ ∞ (fun z => F.weight a z) := by
        rw [show (fun z => F.weight a z) = fun z => F.covector a z + F.weight a 0 from
          funext (fun z => congrFun (F.weight a).decomp z)]
        exact (F.covector a).contDiff.add contDiff_const
      exact contDiff_const.mul hw
    exact ((contDiffAt_const.mul hc.cos.contDiffAt).div hc.sin.contDiffAt
      (F.positive_sine a hx).ne').mul contDiffAt_const
  direction x hx := by
    have ht := ((logSine_deriv (F.positive_sine a hx).ne').comp_hasFDerivAt x
      (F.weight_deriv a x)).mul_const (F.covector a (axis i))
    rw [show fderiv ℝ (fun x => logSine (F.weight a x) * F.covector a (axis i)) x =
      _ from ht.fderiv]
    simp
    ring

/-- For every altitude h and every rank, π²/h² is a lower bound. -/
theorem strip_lower (a : Fin 3) (k : SpectralIndex) :
    π^2 * ‖F.normal a‖^2 ≤ Triangle.eigenvalue F.triangle k := by
  obtain ⟨u,hu,_⟩ := SpecGeo.exists_oriented (Triangle.domain F.triangle) 0
  have he : ‖F.normal a‖ = ‖F.covector a‖ := LinearIsometryEquiv.norm_map _ _
  have ht := lower_of_flux (F.sineFlux a 0) (F.sineFlux a 1)
    (l := π^2 * ‖F.normal a‖^2) Reference.norm_proj (by
      intro x _
      rw [he,Reference.norm_proj]
      simp only [sineFlux]
      exact le_of_eq (by ring)) u
  rw [hu.unit, one_pow, mul_one, hu.energy] at ht
  exact ht.trans (SpecGeo.level_mono _ (show (1 : SpectralIndex) ≤ k from k.property))

end Frame

theorem RatTriangle.strip (T : RatTriangle) (a : Fin 3) (k : SpectralIndex) :
    π^2 * (T.energy a a:ℝ) ≤ Triangle.eigenvalue T.frame.triangle k := by
  rw [← T.inner_eq,real_inner_self_eq_norm_sq]
  exact T.frame.strip_lower a k

def RatTriangle.stripRat (T : RatTriangle) (a : Fin 3) : ℚ :=
  (3.14159265358979323846:ℚ)^2 * T.energy a a

theorem RatTriangle.strip_bound (T : RatTriangle) (a : Fin 3) (k : SpectralIndex) :
    (T.stripRat a : ℝ) ≤ Triangle.eigenvalue T.frame.triangle k := by
  have hp : ((3.14159265358979323846:ℚ):ℝ) ≤ π := by exact_mod_cast Real.pi_gt_d20.le
  apply le_trans _ (T.strip a k)
  rw [stripRat,Rat.cast_mul,Rat.cast_pow]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2)
  rw [← T.inner_eq,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

end ShapeAnalysis.FEM
