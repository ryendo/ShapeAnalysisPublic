import ShapeAnalysis.Schrodinger.Slater
import ShapeAnalysis.Schrodinger.BindingBound
import ShapeAnalysis.Schrodinger.Hydrogen
import Mathlib.Analysis.Convex.Continuous

/-! Equilibrium and binding for the infinite-dimensional axisymmetric
prolate variational problem. The infimum over electronic states need not
be attained for the compactness argument in the nuclear coordinate. -/
noncomputable section
open Set
namespace ShapeAnalysis.Schrodinger.Prolate

/-- Total quotient multiplied by the square of the internuclear distance. -/
def scaled (r : ℝ) (u : State) := (2*K u - 4*r*A u)/M u + r
def bottom (r : ℝ) := sInf (scaled r '' {u | Domain u})
def curve (r : ℝ) := bottom r / r^2

theorem scaled_lower {r : ℝ} (hr : 0 < r) {u : State} (h : Domain u) :
    lower r * r^2 ≤ scaled r u := by
  let q := r^2/(2*(r+1))
  let p := r-q
  have hb : p^2 = q^2 + 2*q := by
    unfold p q
    field_simp
    ring
  have he := integrated h p q (by unfold q; positivity) hb
  have hl : lower r * r^2 = r - (2*p^2+2*q) := by
    unfold lower p q
    field_simp
    ring
  rw [show p+q = r by unfold p; ring] at he
  rw [hl,scaled,← sub_le_iff_le_add,le_div_iff₀ h.pos]
  linarith

theorem bottom_spec {r : ℝ} (hr : 0 < r) :
    IsGLB (scaled r '' {u | Domain u}) (bottom r) := by
  apply isGLB_csInf
  · exact ⟨_,trial,trial_domain,rfl⟩
  · refine ⟨lower r * r^2, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact scaled_lower hr hu

theorem curve_lower {r : ℝ} (hr : 0 < r) : lower r ≤ curve r := by
  rw [curve,le_div_iff₀ (by positivity)]
  apply (bottom_spec hr).2
  rintro _ ⟨u,hu,rfl⟩
  exact scaled_lower hr hu

theorem curve_upper {r : ℝ} (hr : 0 < r) {u : State} (h : Domain u) :
    curve r ≤ scaled r u / r^2 :=
  div_le_div_of_nonneg_right ((bottom_spec hr).1 ⟨u,h,rfl⟩) (sq_nonneg _)

theorem at_two : curve 2 ≤ -(189/326) := by
  apply (curve_upper (by norm_num : (0 : ℝ) < 2) trial_domain).trans
  norm_num [scaled,trial_values.1,trial_values.2.1,trial_values.2.2]

/-- No spectral gap assumption. Infima of affine functions are concave. -/
theorem concave : ConcaveOn ℝ (Ioi 0) bottom := by
  refine ⟨convex_Ioi _, ?_⟩
  intro r hr s hs a b ha hb hab
  have ht := (convex_Ioi (𝕜 := ℝ) (0:ℝ)) hr hs ha hb hab
  apply (bottom_spec ht).2
  rintro _ ⟨u, hu, rfl⟩
  have h1 := (bottom_spec hr).1 (show scaled r u ∈ _ from ⟨u,hu,rfl⟩)
  have h2 := (bottom_spec hs).1 (show scaled s u ∈ _ from ⟨u,hu,rfl⟩)
  simp only [smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)).trans_eq ?_
  unfold scaled
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  linear_combination 2*K u * (M u)⁻¹ * hab

theorem continuous_curve : ContinuousOn curve (Ioi 0) :=
  (concave.continuousOn isOpen_Ioi).div (continuousOn_id.pow 2)
    fun _ hx => pow_ne_zero _ (mem_Ioi.mp hx).ne'

/-- The optimized total energy binds relative to the exact atomic reference.
Every minimizing distance lies in the indicated open interval (bohr). -/
theorem binding :
    (∃ r ∈ Ioi (0:ℝ), IsMinOn curve (Ioi 0) r) ∧
    ∀ r ∈ Ioi (0:ℝ), IsMinOn curve (Ioi 0) r →
      r ∈ Ioo (89/100) 11 ∧ curve r ∈ Icc (-(723/1000)) (-(189/326)) ∧
      ∀ u : Space → ℝ, Admissible u → curve r < quotient 1 u := by
  have hsub : Icc (89/100:ℝ) 11 ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by norm_num) h.1
  constructor
  · obtain ⟨r,hr,he⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc (89/100:ℝ) 11).Nonempty from ⟨2, by norm_num⟩)
      (continuous_curve.mono hsub)
    refine ⟨r,hsub hr,?_⟩
    intro s hs
    by_cases hx : s ∈ Icc (89/100:ℝ) 11
    · exact he hx
    have ht : -(189/326) < curve s := by
      by_contra! hb
      exact hx (Ioo_subset_Icc_self (distance_test hs ((curve_lower hs).trans hb)))
    exact (he (show (2:ℝ) ∈ Icc (89/100:ℝ) 11 by norm_num)).trans (at_two.trans ht.le)
  · intro r hr he
    have hu := (he (show (2:ℝ) ∈ Ioi (0:ℝ) by norm_num)).trans at_two
    have hl := curve_lower hr
    refine ⟨distance_test hr (hl.trans hu), ⟨(lower_uniform hr).trans hl,hu⟩, ?_⟩
    intro u h
    have ht := (hydrogen_ground (b := 1) (by norm_num)).2.2.2
      (show quotient 1 u ∈ _ from ⟨u,h,rfl⟩)
    exact lt_of_le_of_lt hu (lt_of_lt_of_le (by norm_num) ht)

end ShapeAnalysis.Schrodinger.Prolate
