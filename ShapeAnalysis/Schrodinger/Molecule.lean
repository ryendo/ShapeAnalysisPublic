import ShapeAnalysis.Schrodinger.Hardy
import Mathlib.MeasureTheory.Integral.Pi

/-! Clamped nuclei and interacting electrons. Spatial wave functions are real.
A spin sector uses antisymmetry under exchanges within each spin class.
Energy is computed by singling out each electron in turn. -/
noncomputable section
open MeasureTheory Set
namespace ShapeAnalysis.Schrodinger

structure Nuclei (m : ℕ) where
  pos : Fin m → Space
  charge : Fin m → ℝ
  nonneg : ∀ j, 0 ≤ charge j
  positive : 0 < ∑ j, charge j

variable {m n : ℕ} (R : Nuclei m)
def Nuclei.total := ∑ j, R.charge j

def Nuclei.repulsion :=
  ∑ j, ∑ k ∈ Finset.Ioi j, R.charge j * R.charge k / ‖R.pos j - R.pos k‖

def oneBody (u : Space → ℝ) :=
  (∫ x, kin u x)/2 - ∑ j, R.charge j * ∫ x, attraction (R.pos j) u x

structure Slice (u : Space → ℝ) : Prop where
  reg : ∀ a, HardyAt a u
  mass : Integrable (fun x => u x ^ 2)
  kinetic : Integrable (kin u)
  potential : ∀ a, Integrable (attraction a u)

/-- Distribute the kinetic energy in proportion to the nuclear charges. -/
theorem oneBody_lower {u : Space → ℝ} (h : Slice u) :
    -(R.total^2)/2 * (∫ x, u x^2) ≤ oneBody R u := by
  have he (j) := mul_le_mul_of_nonneg_left
    (coulomb_bound (h.reg (R.pos j) |>.toRegularAt) h.mass h.kinetic (h.potential (R.pos j)) R.total) (R.nonneg j)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  simp_rw [show ∀ j, R.charge j * (2 * R.total * ∫ x, attraction (R.pos j) u x) =
    2 * R.total * (R.charge j * ∫ x, attraction (R.pos j) u x) from fun j => by ring] at ht
  rw [← Finset.mul_sum, ← Finset.sum_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < R.total from R.positive)
  unfold oneBody Nuclei.total at *
  linarith

abbrev Config (k : ℕ) := Fin k → Space
abbrev Wave (k : ℕ) := Config k → ℝ

def slice (u : Wave (n+1)) (i : Fin (n+1)) (y : Config n) (x : Space) :=
  u ((MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm (x,y))

def pairDensity (u : Wave (n+1)) (x : Config (n+1)) :=
  (∑ i, ∑ j ∈ Finset.Ioi i, (‖x i - x j‖)⁻¹) * u x ^ 2

/-- Atomic units, including all pairs exactly once. -/
def energy (u : Wave (n+1)) :=
  (∑ i, ∫ y, oneBody R (slice u i y)) + (∫ x, pairDensity u x) + R.repulsion

structure Trial (spin : Fin (n+1) → Bool) (u : Wave (n+1)) : Prop where
  exchange : ∀ i j, i ≠ j → spin i = spin j →
    ∀ x : Config (n+1), u (x ∘ Equiv.swap i j) = -u x
  mass : Integrable (fun x => u x ^ 2)
  unit : (∫ x, u x ^ 2) = 1
  regular : ∀ i, ∀ᵐ y, Slice (slice u i y)
  kfinite : ∀ i, Integrable (fun y => ∫ x, kin (slice u i y) x)
  pfinite : ∀ i a, Integrable (fun y => ∫ x, attraction a (slice u i y) x)
  pairs : Integrable (pairDensity u)

variable {spin : Fin (n+1) → Bool} {u : Wave (n+1)}

theorem Trial.finite (h : Trial spin u) (i : Fin (n+1)) :
    Integrable (fun y => oneBody R (slice u i y)) :=
  ((h.kfinite i).div_const 2).sub (integrable_finsetSum Finset.univ fun j _ =>
    (h.pfinite i (R.pos j)).const_mul (R.charge j))

theorem slice_mass (h : Trial spin u) (i : Fin (n+1)) :
    Integrable (fun y => ∫ x, slice u i y x ^ 2) ∧ (∫ y, ∫ x, slice u i y x ^ 2) = 1 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Space) i).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm
  let f := fun p : Space × Config n => u (e p) ^ 2
  have hf : Integrable f (volume.prod volume) := he.integrable_comp_of_integrable h.mass
  refine ⟨hf.integral_prod_right,?_⟩
  change (∫ y, ∫ x, f (x,y)) = 1
  rw [← integral_prod_symm _ hf]
  exact (he.integral_comp' (fun x => u x ^ 2)).trans h.unit

theorem slice_lower (h : Trial spin u) (i : Fin (n+1)) :
    -(R.total^2)/2 ≤ ∫ y, oneBody R (slice u i y) := by
  obtain ⟨hi,hm⟩ := slice_mass h i
  have hl := integral_mono_ae (hi.const_mul (-(R.total^2)/2)) (h.finite R i)
    ((h.regular i).mono fun y hy => oneBody_lower R hy)
  rwa [integral_const_mul, hm, mul_one] at hl

theorem energy_lower (h : Trial spin u) :
    R.repulsion - ((n:ℝ)+1) * R.total^2 / 2 ≤ energy R u := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => slice_lower R h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hs
  have hp : 0 ≤ ∫ x, pairDensity u x := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  unfold energy
  linarith

/-- A variational BO value is the greatest lower bound over a nonempty
trial domain. A collision is not a valid nuclear configuration. -/
def BO (s : Fin (n+1) → Bool) (v : ℝ) : Prop :=
  Function.Injective R.pos ∧ (∃ u, Trial s u) ∧
    IsGLB (energy R '' {u | Trial s u}) v

theorem BO.lower {v : ℝ} (h : BO R spin v) :
    R.repulsion - ((n:ℝ)+1) * R.total^2 / 2 ≤ v := by
  apply h.2.2.2
  rintro _ ⟨w, hw, rfl⟩
  exact energy_lower R hw

theorem BO.upper {v : ℝ} (h : BO R spin v) (hw : Trial spin u) : v ≤ energy R u :=
  h.2.2.1 ⟨u,hw,rfl⟩

end ShapeAnalysis.Schrodinger
