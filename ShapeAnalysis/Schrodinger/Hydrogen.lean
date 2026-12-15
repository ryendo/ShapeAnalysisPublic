import ShapeAnalysis.Schrodinger.Coulomb
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-! The Slater orbital attains the sharp lower bound against all admissible
three-dimensional competitors, including non-spherical ones. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace ShapeAnalysis.Schrodinger

/-- Trial domain for the unbounded one-centre problem. -/
structure Admissible (u : Space → ℝ) : Prop extends RegularAt 0 u where
  mass : Integrable (fun x => u x ^ 2)
  kinetic : Integrable (kin u)
  potential : Integrable (attraction 0 u)
  nonzero : 0 < ∫ x, u x ^ 2

def quotient (z : ℝ) (u : Space → ℝ) : ℝ :=
  ((∫ x, kin u x)/2 - z * ∫ x, attraction 0 u x) / ∫ x, u x^2

def orbital (b : ℝ) (x : Space) := Real.exp (-b * ‖x‖)

variable {b : ℝ}

private lemma moment (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun r : ℝ => r^k * Real.exp (-(2*b) * r)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) (show (0:ℝ) < 1 by norm_num)
    (show 0 < 2*b by positivity)

private lemma density (b r : ℝ) :
    Real.exp (-b*r)^2 = Real.exp (-(2*b)*r) := by
  rw [sq, ← Real.exp_add]
  ring_nf

lemma orbital_kin (b : ℝ) (x : Space) (hx : x ≠ 0) :
    kin (orbital b) x = b^2 * orbital b x ^ 2 := by
  have hn : DifferentiableAt ℝ (‖·‖) x := (hasFDerivAt_id (𝕜 := ℝ) x).differentiableAt.norm ℝ hx
  have hd := (hn.hasFDerivAt.const_mul (-b)).exp
  unfold kin orbital
  rw [hd.fderiv, norm_smul, norm_smul, norm_fderiv_norm hn]
  simp [Real.norm_eq_abs, mul_pow, mul_comm]

private lemma flux_eq (b : ℝ) (w : Direction) (r : ℝ) (hr : 0 < r) :
    flux (ray 0 (orbital b) w) r = r^2 * Real.exp (-(2*b)*r) := by
  simp [flux, ray, orbital, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← neg_mul, density]

private lemma dflux (b : ℝ) (w : Direction) (r : ℝ) (hr : 0 < r) :
    deriv (flux (ray 0 (orbital b) w)) r =
      2 * (r^1 * Real.exp (-(2*b) * r)) - 2*b * (r^2 * Real.exp (-(2*b) * r)) := by
  have he : flux (ray 0 (orbital b) w) =ᶠ[𝓝 r]
      (fun s : ℝ => s^2 * Real.exp (-(2*b)*s)) :=
    (lt_mem_nhds hr).mono fun s hs => flux_eq b w s hs
  have h := ((hasDerivAt_id' r).pow 2).mul (((hasDerivAt_id' r).const_mul (-(2*b))).exp)
  rw [he.deriv_eq, show deriv (fun s : ℝ => s^2 * Real.exp (-(2*b)*s)) r = _ from h.deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem orbital_admissible (hb : 0 < b) : Admissible (orbital b) := by
  have hm : Integrable (fun x => orbital b x ^ 2) := by
    simp only [orbital, density]
    rw [integrable_fun_norm_addHaar (volume : Measure Space) (f := fun r => Real.exp (-(2*b)*r))]
    simpa [Space] using moment hb 2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hm, ?_, ?_, ?_⟩
  · intro x hx
    exact (((hasFDerivAt_id (𝕜 := ℝ) x).differentiableAt.norm ℝ hx).const_mul (-b)).exp
  · unfold orbital
    fun_prop
  · intro w
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (2*b) (by positivity)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    simpa using (flux_eq b w r hr).symm
  · intro w
    apply (((moment hb 1).const_mul 2).sub ((moment hb 2).const_mul (2*b))).congr
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => (dflux b w r hr).symm)
  · apply (hm.const_mul (b^2)).congr
    filter_upwards [show ∀ᵐ x : Space, x ≠ 0 from by simp [ae_iff]] with x hx
    exact (orbital_kin b x hx).symm
  · change Integrable (fun x => orbital b x ^ 2 / ‖x - 0‖)
    simp only [orbital, density, sub_zero]
    rw [integrable_fun_norm_addHaar (volume : Measure Space) (f := fun r => Real.exp (-(2*b)*r) / r)]
    simp only [Space, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    apply (moment hb 1).congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    have : 0 < r := hr
    field_simp
  · exact integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (by unfold orbital; fun_prop) hm (fun _ => sq_nonneg _) (by simp [orbital])


theorem orbital_virial (hb : 0 < b) :
    (∫ x, attraction 0 (orbital b) x) = b * ∫ x, orbital b x ^ 2 := by
  have h := orbital_admissible hb
  let f := fun x => attraction 0 (orbital b) x - b * orbital b x ^ 2
  have hi : Integrable f := h.potential.sub (h.mass.const_mul b)
  have hz : (∫ x, f x) = 0 := by
    rw [polar 0 f hi]
    apply integral_eq_zero_of_ae
    filter_upwards with w
    calc
      _ = ∫ r in Ioi (0 : ℝ), (1/2 : ℝ) * deriv (flux (ray 0 (orbital b) w)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr' : 0 < r := hr
        dsimp only
        rw [dflux b w r hr']
        simp only [f, attraction, sub_zero, add_zero, norm_smul, unit_norm, Real.norm_eq_abs,
          abs_of_pos hr', mul_one, orbital, density]
        field_simp
      _ = 0 := by rw [integral_const_mul, h.flux_integral, mul_zero]
  unfold f at hz
  rw [integral_sub h.potential (h.mass.const_mul _), integral_const_mul] at hz
  exact sub_eq_zero.mp hz

/-- Exact Rayleigh quotient, including for an imperfect exponent. -/
theorem orbital_error (hb : 0 < b) (z : ℝ) :
    quotient z (orbital b) = -(z^2)/2 + (b-z)^2/2 := by
  have h := orbital_admissible hb
  have ke : (∫ x, kin (orbital b) x) = b^2 * ∫ x, orbital b x ^ 2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : Space, x ≠ 0 from by simp [ae_iff]] with x hx
    exact orbital_kin b x hx
  rw [quotient, ke, orbital_virial hb, div_eq_iff h.nonzero.ne']
  ring

/-- Exact ground energy and an attaining state in the indicated form domain. -/
theorem hydrogen_ground (hz : 0 < b) :
    Admissible (orbital b) ∧ quotient b (orbital b) = -(b^2)/2 ∧
      IsLeast (quotient b '' {u | Admissible u}) (-(b^2)/2) := by
  have e : quotient b (orbital b) = -(b^2)/2 := by simp [orbital_error hz]
  refine ⟨orbital_admissible hz, e, ⟨orbital b, orbital_admissible hz, e⟩, ?_⟩
  rintro _ ⟨u, hu : Admissible u, rfl⟩
  rw [quotient, le_div_iff₀ hu.nonzero]
  linarith [coulomb_bound hu.toRegularAt hu.mass hu.kinetic hu.potential b]


/-- Pointwise radial equation away from the Coulomb pole, with angular momentum zero. -/
def radialHamiltonian (z : ℝ) (v : ℝ → ℝ) (r : ℝ) :=
  -(deriv (deriv v) r + 2/r * deriv v r)/2 - z/r * v r

theorem orbital_equation (z r : ℝ) (hr : 0 < r) :
    radialHamiltonian z (fun t => Real.exp (-z*t)) r =
      -(z^2)/2 * Real.exp (-z*r) := by
  have h (t : ℝ) : HasDerivAt (fun s => Real.exp (-z*s)) (-z * Real.exp (-z*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-z)).exp
  have he : deriv (fun s => Real.exp (-z*s)) = fun s => -z * Real.exp (-z*s) :=
    funext fun s => (h s).deriv
  unfold radialHamiltonian
  rw [he, ((h r).const_mul (-z)).deriv]
  field_simp
  ring

end ShapeAnalysis.Schrodinger
