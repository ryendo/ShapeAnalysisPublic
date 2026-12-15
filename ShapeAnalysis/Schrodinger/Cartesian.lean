import ShapeAnalysis.Schrodinger.Hydrogen
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The Cartesian differential expression for a real Coulomb Hamiltonian.
We sum second derivatives along unit coordinate lines. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace ShapeAnalysis.Schrodinger

def line (x : Space) (i : Fin 3) (t : ℝ) : Space :=
  x + t • EuclideanSpace.single i 1

def laplace (u : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, deriv (deriv (u ∘ line x i)) 0

def hamiltonian (z : ℝ) (u : Space → ℝ) (x : Space) : ℝ :=
  -laplace u x / 2 - z / ‖x‖ * u x

variable {x : Space} {i : Fin 3} {t : ℝ}

private theorem radius_deriv (h : line x i t ≠ 0) :
    HasDerivAt (fun s => ‖line x i s‖) ((x i + t) / ‖line x i t‖) t := by
  have hl : HasDerivAt (line x i) (EuclideanSpace.single i 1) t := by
    simpa only [one_smul,line] using!
      (((hasDerivAt_id' t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add x)
  have hi : inner ℝ (line x i t) (EuclideanSpace.single i 1) = x i + t := by
    simp [EuclideanSpace.inner_single_right,line]
  simpa only [hi,Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
    using hl.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))

private theorem radial_second (hx : x ≠ 0) (i : Fin 3) {v : ℝ → ℝ}
    (h : ∀ r > 0, DifferentiableAt ℝ v r)
    (h' : DifferentiableAt ℝ (deriv v) ‖x‖) :
    deriv (deriv ((fun y : Space => v ‖y‖) ∘ line x i)) 0 =
      (deriv (deriv v) ‖x‖ / ‖x‖^2 - deriv v ‖x‖ / ‖x‖^3) * x i ^ 2 +
      deriv v ‖x‖ / ‖x‖ := by
  have he : line x i 0 = x := by simp [line]
  have hr := radius_deriv (show line x i 0 ≠ 0 by rwa [he])
  have hg : deriv ((fun y : Space => v ‖y‖) ∘ line x i) =ᶠ[𝓝 0]
      fun t => deriv v ‖line x i t‖ * ((x i + t) / ‖line x i t‖) := by
    have ht : ∀ᶠ t in 𝓝 (0:ℝ), line x i t ≠ 0 :=
      (show Continuous (line x i) by unfold line; fun_prop).continuousAt.eventually_ne
        (by rwa [he])
    filter_upwards [ht] with t ht
    exact ((h _ (norm_pos_iff.mpr ht)).hasDerivAt.comp t (radius_deriv ht)).deriv
  have hd : HasDerivAt (deriv v) (deriv (deriv v) ‖x‖) ‖line x i 0‖ := by
    rw [he]; exact h'.hasDerivAt
  have hn : ‖line x i 0‖ ≠ 0 := by rw [he]; exact norm_ne_zero_iff.mpr hx
  have hs := (hd.comp 0 hr).mul (((hasDerivAt_id' (0:ℝ)).const_add (x i)).div hr hn)
  rw [hg.deriv_eq]
  refine hs.deriv.trans ?_
  simp only [Function.comp_apply,Pi.div_apply,he,add_zero]
  have := norm_pos_iff.mpr hx
  field_simp
  ring

theorem radial_laplace (hx : x ≠ 0) {v : ℝ → ℝ}
    (h : ∀ r > 0, DifferentiableAt ℝ v r)
    (h' : DifferentiableAt ℝ (deriv v) ‖x‖) :
    laplace (fun y => v ‖y‖) x =
      deriv (deriv v) ‖x‖ + 2 / ‖x‖ * deriv v ‖x‖ := by
  have hn : (∑ i, x i ^ 2) = ‖x‖^2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  unfold laplace
  simp_rw [fun i => radial_second hx i h h']
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hn,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have := norm_pos_iff.mpr hx
  norm_num
  field_simp
  ring

theorem orbital_cartesian (z : ℝ) (hx : x ≠ 0) :
    hamiltonian z (orbital z) x = -(z^2)/2 * orbital z x := by
  let v := fun t : ℝ => Real.exp (-z*t)
  have hd (t) : HasDerivAt v (-z * v t) t := by
    simpa [v,mul_comm] using ((hasDerivAt_id' t).const_mul (-z)).exp
  have hd' : DifferentiableAt ℝ (deriv v) ‖x‖ := by
    rw [show deriv v = fun t => -z * v t from funext fun t => (hd t).deriv]
    exact ((hd _).const_mul _).differentiableAt
  unfold hamiltonian
  rw [show laplace (orbital z) x = _ from
    radial_laplace hx (fun r _ => (hd r).differentiableAt) hd']
  exact orbital_equation z _ (norm_pos_iff.mpr hx)

/-- A square-integrable nonzero state solving the equation almost everywhere
and realizing the exact variational minimum. -/
theorem ground_eigenpair {z : ℝ} (hz : 0 < z) :
    Admissible (orbital z) ∧
    (∀ᵐ x, hamiltonian z (orbital z) x = -(z^2)/2 * orbital z x) ∧
    quotient z (orbital z) = -(z^2)/2 ∧
    IsLeast (quotient z '' {u | Admissible u}) (-(z^2)/2) := by
  refine ⟨(hydrogen_ground hz).1,?_,(hydrogen_ground hz).2⟩
  filter_upwards [show ∀ᵐ x : Space, x ≠ 0 from by simp [ae_iff]] with x hx
  exact orbital_cartesian z hx

end ShapeAnalysis.Schrodinger
