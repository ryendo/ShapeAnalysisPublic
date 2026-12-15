import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sharp three-dimensional Coulomb form estimate, in atomic units.
The argument applies to nonradial functions. We integrate a flux along
each ray. The value assigned to the potential at a nucleus is immaterial. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace ShapeAnalysis.Schrodinger

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Direction := sphere (0 : Space) 1

theorem unit_norm (w : Direction) : ‖(w : Space)‖ = 1 := by
  simp

/-- Polar integration, also useful for densities with angular dependence. -/
theorem polar (a : Space) (f : Space → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ w : Direction, (∫ r in Ioi (0 : ℝ),
      r^2 * f (r • (w : Space) + a)) ∂(volume : Measure Space).toSphere := by
  let e := homeomorphUnitSphereProd Space
  let g : Direction × Ioi (0 : ℝ) → ℝ := fun p => f (p.2.val • (p.1 : Space) + a)
  have he := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have dim : Module.finrank ℝ Space - 1 = 2 := by simp [Space]
  rw [dim] at he
  have eq : g ∘ e = fun x => f (x.val + a) := by
    funext x
    change f _ = _
    have h := homeomorphUnitSphereProd_symm_apply_coe Space (e x)
    rw [show (homeomorphUnitSphereProd Space).symm (e x) = x from e.symm_apply_apply x] at h
    exact congrArg (fun y => f (y + a)) h.symm
  have hg : Integrable g ((volume : Measure Space).toSphere.prod (.volumeIoiPow 2)) := by
    have h := (he.integrable_comp_emb e.measurableEmbedding (g := g)).mp
    rw [eq] at h
    apply h
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      (hf.comp_add_right a).integrableOn
  have h := he.integral_comp e.measurableEmbedding g
  change (∫ x, (g ∘ e) x ∂_) = _ at h
  rw [eq, integral_subtype_comap (measurableSet_singleton _).compl (fun x => f (x+a)),
    restrict_compl_singleton, integral_add_right_eq_self] at h
  rw [h, integral_prod g hg]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Measure.volumeIoiPow, ENNReal.ofReal, g]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r ^ 2) • f (r • (w : Space) + a))]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

def kin (u : Space → ℝ) (x : Space) : ℝ := ‖fderiv ℝ u x‖^2
def attraction (a : Space) (u : Space → ℝ) (x : Space) : ℝ := u x ^ 2 / ‖x-a‖
def ray (a : Space) (u : Space → ℝ) (w : Direction) (r : ℝ) := u (r • (w : Space) + a)
def flux (v : ℝ → ℝ) (r : ℝ) := r^2 * v r ^ 2

/-- Boundary and differentiability conditions for a single centre. No
spectral information or energy inequalities are part of this contract. -/
structure RegularAt (a : Space) (u : Space → ℝ) : Prop where
  diff : ∀ x, x ≠ a → DifferentiableAt ℝ u x
  cont : ContinuousAt u a
  tail : ∀ w, Tendsto (flux (ray a u w)) atTop (𝓝 0)
  integrable : ∀ w, IntegrableOn (deriv (flux (ray a u w))) (Ioi 0)

theorem RegularAt.flux_integral {a : Space} {u : Space → ℝ} (h : RegularAt a u)
    (w : Direction) : ∫ r in Ioi (0 : ℝ), deriv (flux (ray a u w)) r = 0 := by
  have hcont : ContinuousAt (ray a u w) 0 := by
    have ha : ContinuousAt u ((0 : ℝ) • (w : Space) + a) := by simpa using h.cont
    exact ha.comp (f := fun r : ℝ => r • (w : Space) + a) (by fun_prop)
  have hdiff (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : DifferentiableAt ℝ (flux (ray a u w)) r := by
    have hn : r • (w : Space) + a ≠ a := by
      have he : ‖(r • (w : Space) + a) - a‖ = r := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp hr)]
      intro e
      rw [e, sub_self, norm_zero] at he
      exact (mem_Ioi.mp hr).ne he
    have hd : DifferentiableAt ℝ (ray a u w) r :=
      (h.diff _ hn).comp r (f := fun s : ℝ => s • (w : Space) + a) (by fun_prop)
    unfold flux
    fun_prop
  have hc : ContinuousWithinAt (flux (ray a u w)) (Ici 0) 0 := by
    unfold flux
    exact (show ContinuousAt (fun r : ℝ => r^2 * ray a u w r ^ 2) 0 by fun_prop).continuousWithinAt
  simpa [flux] using integral_Ioi_of_hasDerivAt_of_tendsto hc
    (fun r hr => (hdiff r hr).hasDerivAt) (h.integrable w) (h.tail w)

theorem ray_bound {a : Space} {u : Space → ℝ} (h : RegularAt a u)
    (w : Direction) (z r : ℝ) (hr : 0 < r) :
    -z * deriv (flux (ray a u w)) r ≤
      r^2 * (kin u (r • (w : Space) + a) - 2*z * attraction a u (r • (w : Space) + a)
        + z^2 * u (r • (w : Space) + a)^2) := by
  let x := r • (w : Space) + a
  have hx : ‖x-a‖ = r := by simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hd := (h.diff x (by intro he; rw [he, sub_self, norm_zero] at hx; exact hr.ne hx)).hasFDerivAt
  have hs : HasDerivAt (fun t : ℝ => t • (w : Space) + a) (w : Space) r := by
    simpa using ((hasDerivAt_id' r).smul_const (w : Space)).add_const a
  have hu : HasDerivAt (ray a u w) (fderiv ℝ u x w) r :=
    hd.comp_hasDerivAt r hs
  have df := ((hasDerivAt_id' r).pow 2).mul (hu.pow 2)
  rw [show deriv (flux (ray a u w)) r = _ from df.deriv]
  have hb := (fderiv ℝ u x).le_opNorm (w : Space)
  rw [unit_norm, mul_one, Real.norm_eq_abs] at hb
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hb'
  simp only [Pi.pow_apply, kin, attraction, ray, ← show x = r • (w : Space) + a from rfl, hx, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hb'),
    sq_nonneg (r * (fderiv ℝ u x w + z * u x))]

/-- Lower bound with the sharp hydrogenic constant. -/
theorem coulomb_bound {a : Space} {u : Space → ℝ} (h : RegularAt a u)
    (hm : Integrable (fun x => u x ^ 2)) (hk : Integrable (kin u))
    (hp : Integrable (attraction a u)) (z : ℝ) :
    2*z * (∫ x, attraction a u x) ≤ (∫ x, kin u x) + z^2 * ∫ x, u x^2 := by
  let f := fun x => kin u x - 2*z * attraction a u x + z^2 * u x^2
  have hi : Integrable f := (hk.sub (hp.const_mul (2*z))).add (hm.const_mul _)
  have h0 : 0 ≤ ∫ x, f x := by
    rw [polar a f hi]
    apply integral_nonneg
    intro w
    let g := fun r : ℝ => r^2 * f (r • (w : Space) + a)
    change 0 ≤ ∫ r in Ioi (0 : ℝ), g r
    by_cases hg : IntegrableOn g (Ioi 0)
    · have b := integral_mono_ae ((h.integrable w).const_mul (-z)) hg
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => ray_bound h w z r hr))
      rw [integral_const_mul, h.flux_integral, mul_zero] at b
      exact b
    · rw [integral_undef hg]
  unfold f at h0
  rw [integral_add (hk.sub' (hp.const_mul _)) (hm.const_mul _),
    integral_sub hk (hp.const_mul _), integral_const_mul, integral_const_mul] at h0
  linarith

end ShapeAnalysis.Schrodinger
