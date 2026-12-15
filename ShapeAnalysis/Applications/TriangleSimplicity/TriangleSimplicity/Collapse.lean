import TriangleSimplicity.Potential
import TriangleSimplicity.Geometry
import Mathlib.Analysis.Real.Pi.Bounds

/-! Fixed-strip reduction. The full strip and individual fibres give
two independent lower bounds. Neither uses a moving energy projection. -/
noncomputable section
open Real ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry SpectralGeometry.Sobolev
namespace TriangleSimplicity.Collapse

abbrev V (T : Triangle) := zeroGraph (domain T)
def mass {T : Triangle} (u : V T) := ‖valueZero (domain T) u‖^2
def energy {T : Triangle} (u : V T) := ‖gradZero (domain T) u‖^2

/-- The unit-base problem has to be dilated by TWO before shifting. -/
def delta (y : ℝ) := (2*y) ^ (2/3:ℝ)
def shift (y l : ℝ) := (delta y)^2 * (l/4 - π^2/(2*y)^2)
def threshold (y b : ℝ) := 4 * (π^2/(2*y)^2 + b / (delta y)^2)

theorem delta_pos {y : ℝ} (hy : 0 < y) : 0 < delta y := by unfold delta; positivity

theorem delta_cube {y : ℝ} (hy : 0 < y) : delta y ^ 3 = (2*y)^2 := by
  rw [delta, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem delta_bound {y : ℝ} (hy : 0 < y) (ht : y ≤ 0.0262) : delta y ≤ 0.1401 := by
  apply (pow_le_pow_iff_left₀ (delta_pos hy).le (by norm_num) (by decide : 3 ≠ 0)).mp
  rw [delta_cube hy]
  nlinarith

theorem undo {y : ℝ} (hy : 0 < y) (l : ℝ) : threshold y (shift y l) = l := by
  unfold threshold shift
  rw [mul_div_cancel_left₀ _ (sq_pos_of_pos (delta_pos hy)).ne']
  ring

def shiftedForm {T : Triangle} (y : ℝ) (u : V T) :=
  (delta y)^2 * (energy u / 4 - π^2/(2*y)^2 * mass u)

theorem shift_quotient {T : Triangle} (y : ℝ) {u : V T} (hu : u ≠ 0) :
    shift y (variationalRayleighQuotient (SpecGeo.problem (domain T)) u) =
      shiftedForm y u / mass u := by
  have hm : mass u ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (SpecGeo.Pullback.value_injective _)).mpr hu))
  rw [SpecGeo.Pullback.quotient]
  change shift y (energy u / mass u) = _
  unfold shift shiftedForm
  field_simp

theorem threshold_mono {y : ℝ} (hy : 0 < y) : StrictMono (threshold y) := by
  intro a b h
  unfold threshold
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (div_lt_div_of_pos_right h (sq_pos_of_pos (delta_pos hy))) _) (by norm_num)

/-- A sufficient upper certificate. A common positive normalization factor
is immaterial to the sign. -/
def TrialInput (T : Triangle) (x y : ℝ) : Prop :=
  ∀ p ∈ Ritz.pieces, (p.lo:ℝ) ≤ 64*(2*x-1) → 64*(2*x-1) ≤ p.hi →
  ∃ (J : (ℝ × ℝ) →ₗ[ℝ] V T) (c : ℝ), 0 < c ∧
    (∀ z, J z = 0 → ∀ t ∈ Set.Ioo (0:ℝ) 1, Ritz.trial p.left z.1 z.2 t = 0) ∧
    ∀ z, shiftedForm y (J z) - 21.1 * mass (J z) =
      c * (Ritz.wing p.left (delta y) (1+(2*x-1)) z.1 z.2 + Ritz.wing p.right (delta y) (1-(2*x-1)) z.1 z.2)

theorem upper {T x y} (p : Chart T x y) (ht : y ≤ 0.0262) (H : TrialInput T x y) :
    eigenvalue T 2 ≤ threshold y 21.1 := by
  obtain ⟨q,hq,hl,hu,h⟩ := Ritz.two_trials (s := 2*x-1) (delta_pos p.height) (delta_bound p.height ht) (by linarith [p.half]) (by linarith [p.lt_one])
  obtain ⟨J,c,hc,hz,he⟩ := H q hq hl hu
  have hJ : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z h0
    obtain ⟨a,b⟩ := Ritz.rank hq (hz z h0)
    exact Prod.ext a b
  refine SpecGeo.upper_of_injection (domain T) J hJ ?_ ?_
  · rw [Module.finrank_prod]; norm_num
  intro z hz
  have hn := (map_ne_zero_iff J hJ).mpr hz
  have hm : 0 < mass (J z) := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (SpecGeo.Pullback.value_injective _)).mpr hn))
  rw [← undo p.height (variationalRayleighQuotient _ _), (threshold_mono p.height).le_iff_le,
    shift_quotient _ hn, div_le_iff₀ hm]
  exact sub_nonpos.mp ((he z).trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le (h _ _).2.2.2.2))

/-- A jump-free comparison on each of the two linear wings. Here z is
the scaled distance from the peak divided by the wing length. -/
theorem potential_floor {d z : ℝ} (hd : 0 < d) (ht : d*z < 1) :
    2*π^2*z ≤ π^2/d * ((1-d*z)⁻¹^2 - 1) := by
  have hn := sub_pos.mpr ht
  have eq : π^2/d * ((1-d*z)⁻¹^2 - 1) - 2*π^2*z =
      π^2*d*z^2*(3-2*d*z)/(1-d*z)^2 := by field_simp; ring
  rw [← sub_nonneg, eq]
  have : 0 < 3-2*d*z := by linarith
  positivity

/-- X is the horizontal energy of the fixed first coefficient. Z is
its first absolute moment with the reciprocal wing lengths. M is total
mass, m projected mass. -/
theorem split_estimate {d E M m X Z : ℝ} (hd : 0 < d) (ht : d ≤ 0.1401)
    (hm : m ≤ M) (hz : 0 ≤ Z)
    (fibre : X + 2*π^2*Z ≤ E)
    (strip : X + 3*π^2/d*(M-m) ≤ E)
    (model : 21.3*m ≤ X + 17.7*Z) : 21.3*M ≤ E := by
  have hp : (3.1415:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le _
  have hp' : (21.3:ℝ) ≤ 0.102*(3*π^2/d) := by
    rw [← mul_div_assoc,le_div_iff₀ hd]; linarith
  have hv : (17.7:ℝ) ≤ 0.898*(2*π^2) := by linarith
  linarith only [model,fibre,strip,mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_right hv hz]

/-- Scalar information after projection. Reduction.lean constructs this
from the two strip estimates and the checked scalar coercivity theorem. -/
structure Comparison (T : Triangle) (y : ℝ) where
  moments : V T →ₗ[ℝ] ℝ × ℝ
  projected : V T → ℝ
  horizontal : V T → ℝ
  weighted : V T → ℝ
  contract (u) : projected u ≤ mass u
  nonneg (u) : 0 ≤ weighted u
  fibre (u) : horizontal u + 2*π^2*weighted u ≤ shiftedForm y u
  strip (u) : horizontal u + 3*π^2/delta y*(mass u - projected u) ≤ shiftedForm y u
  model (u) : moments u = 0 → 21.3*projected u ≤ horizontal u + 17.7*weighted u

theorem lower {T : Triangle} {y : ℝ} (hy : 0 < y) (ht : y ≤ 0.0262)
    (F : Comparison T y) : threshold y 21.3 ≤ eigenvalue T 3 := by
  refine SpecGeo.lower_of_trials (domain T) (k := 3) ?_
  intro L
  let A := F.moments.comp L.carrier.subtype
  have h : ¬ Function.Injective A := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin,Module.finrank_prod] at hle
    norm_num at hle
    exact (by decide : ¬ (3:ℕ) ≤ 2) hle
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp h
  let z := u-v
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hz' : (z:V T) ≠ 0 := fun h' => hz (Subtype.ext h')
  have hm : 0 < mass (z:V T) := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (L.gamma_ne_zero z hz))
  have h0 : F.moments z = 0 := by change A (u-v) = 0; rw [map_sub,he,sub_self]
  refine ⟨z,hz,?_⟩
  rw [← undo hy (variationalRayleighQuotient _ _), (threshold_mono hy).le_iff_le,
    shift_quotient _ hz', le_div_iff₀ hm]
  exact split_estimate (delta_pos hy) (delta_bound hy ht) (F.contract z) (F.nonneg z)
    (F.fibre z) (F.strip z) (F.model z h0)

theorem gap {T x y} (p : Chart T x y) (ht : y ≤ 0.0262)
    (H : TrialInput T x y) (F : Comparison T y) :
    eigenvalue T 2 < eigenvalue T 3 :=
  (upper p ht H).trans_lt ((threshold_mono p.height (by norm_num : (21.1:ℝ) < 21.3)).trans_le
    (lower p.height ht F))

end TriangleSimplicity.Collapse
