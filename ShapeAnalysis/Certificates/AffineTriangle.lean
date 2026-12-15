import ShapeAnalysis.Applications.ReferenceTriangle.SineSpectrum
import ShapeAnalysis.Certificates.TriangleP1
import Mathlib.Analysis.Real.Pi.Bounds

/-! All-rank affine comparison with exact rational distortion tests. -/
open Set SpectralGeometry Real
noncomputable section
namespace ShapeAnalysis.FEM.RatTriangle
variable (T : RatTriangle)

def chart : Plane →ᵃ[ℝ] Plane where
  toFun z := ((z 0 + 1)/3) • (T.vertex 0 - T.vertex 2) +
    ((z 1 + 1)/3) • (T.vertex 1 - T.vertex 2) + T.vertex 2
  linear := (1/3:ℝ) •
    (((EuclideanSpace.proj 0).toLinearMap.smulRight (T.vertex 0 - T.vertex 2)) +
    ((EuclideanSpace.proj 1).toLinearMap.smulRight (T.vertex 1 - T.vertex 2)))
  map_vadd' p v := by ext k; simp; ring

def coords (z : Plane) : Plane := !₂[3 * T.weight 0 z - 1, 3 * T.weight 1 z - 1]

set_option maxHeartbeats 600000 in
theorem bijective_chart : Function.Bijective T.chart := by
  have hl : Function.LeftInverse T.coords T.chart := by
    intro z
    ext k
    fin_cases k <;> simp [coords,chart,weight,vertex,dx,dy] <;>
      field_simp [T.det_ne] <;> simp [orientedDet] <;> ring
  refine ⟨hl.injective,fun z => ⟨T.coords z,?_⟩⟩
  have h := T.reconstruct z
  have e := T.total z
  rw [Fin.sum_univ_three] at h e
  rw [show T.weight 2 z = 1 - T.weight 0 z - T.weight 1 z by linarith] at h
  exact Eq.trans (by ext k; simp [chart,coords]; ring) h

def toTriangle : Plane ≃ᴬ[ℝ] Plane :=
  AffineEquiv.toContinuousAffineEquiv (AffineEquiv.ofBijective T.bijective_chart)

theorem image : Triangle.transform Reference.frame.triangle T.toTriangle = T.frame.triangle := by
  apply Affine.Simplex.ext
  intro i
  change T.chart (Reference.frame.vertex i) = T.vertex i
  fin_cases i <;> norm_num [chart,Reference.frame,Reference.point]
  rfl

def product (i j : Fin 3) : ℚ :=
  (T.x i-T.x 2)*(T.x j-T.x 2) + (T.y i-T.y 2)*(T.y j-T.y 2)

theorem norm_formula (v : Plane) :
    9 * ‖T.toTriangle.toAffineEquiv.linear v‖^2 =
      (T.product 0 0 : ℝ) * (v 0)^2 + (T.product 1 1 : ℝ) * (v 1)^2 +
      2 * (T.product 0 1 : ℝ) * v 0 * v 1 := by
  change 9 * ‖T.chart.linear v‖^2 = _
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,chart,vertex,product]
  ring

private theorem quadratic (a b c t x y : ℝ) (ht : 0 ≤ t)
    (h : (a-b)^2+4*c^2 ≤ t^2) :
    |2*(a*x^2+b*y^2+2*c*x*y)-(a+b)*(x^2+y^2)| ≤ t*(x^2+y^2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  nlinarith only [sq_nonneg (2*c*(x^2-y^2)-2*(a-b)*x*y)]

def trace := T.product 0 0 + T.product 1 1
def discr := (T.product 0 0 - T.product 1 1)^2 + 4*(T.product 0 1)^2

theorem bounds {t : ℚ} (ht : 0 ≤ t) (h : T.discr ≤ t^2) (v : Plane) :
    ((T.trace:ℝ)-t) * ‖v‖^2 ≤ 18 * ‖T.toTriangle.toAffineEquiv.linear v‖^2 ∧
    18 * ‖T.toTriangle.toAffineEquiv.linear v‖^2 ≤ ((T.trace:ℝ)+t) * ‖v‖^2 := by
  have he := abs_le.mp (quadratic (T.product 0 0) (T.product 1 1) (T.product 0 1) t
    (v 0) (v 1) (by exact_mod_cast ht) (by unfold discr at h; exact_mod_cast h))
  have hv : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  rw [hv,trace,Rat.cast_add]
  constructor <;> linarith [T.norm_formula v]

/-- A sharp comparison at similarity, with multiplicities. -/
theorem affine_spectrum (k : SpectralIndex) {t : ℚ} (ht : 0 ≤ t)
    (h : T.discr ≤ t^2) (hp : t < T.trace) :
    let N := (SineCount.radiusSq k.val : ℝ)
    Triangle.eigenvalue T.frame.triangle k ∈
      Icc (2*N*π^2/((T.trace:ℝ)+t)) (2*N*π^2/((T.trace:ℝ)-t)) := by
  have ha : 0 < (T.trace:ℝ) - t := sub_pos.mpr (by exact_mod_cast hp)
  have hb : 0 < (T.trace:ℝ) + t := by linarith [show (0:ℝ) ≤ t by exact_mod_cast ht]
  let A := ((T.trace:ℝ)+t)/18
  let B := 18/((T.trace:ℝ)-t)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have h₁ (v : Plane) : ‖T.toTriangle.toAffineEquiv.linear v‖ ≤ √A * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hA.le]
    unfold A
    linarith [(T.bounds ht h v).2]
  have h₂ (v : Plane) : ‖T.toTriangle.symm.toAffineEquiv.linear v‖ ≤ √B * ‖v‖ := by
    have he := (T.bounds ht h (T.toTriangle.toAffineEquiv.linear.symm v)).1
    rw [LinearEquiv.apply_symm_apply] at he
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hB.le]
    unfold B
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    exact he
  have href := Reference.Sine.exact_level k
  have hu := Triangle.affine_enclosure_on Reference.frame.triangle k (univ : Set Unit)
    (fun _ => T.toTriangle) (mem_Icc.mpr ⟨href.ge,href.le⟩)
    (Real.sqrt_pos.mpr hA) (Real.sqrt_nonneg B) (fun _ _ => h₁) (fun _ _ => h₂) (mem_univ ())
  rw [T.image,Real.sq_sqrt hA.le,Real.sq_sqrt hB.le] at hu
  dsimp
  unfold A B at hu
  constructor
  · exact le_trans (le_of_eq (by field_simp; ring)) hu.1
  · exact hu.2.trans_eq (by ring)

def affineLo (N : ℕ) (t : ℚ) : ℚ := 2*N*(3.14159265358979323846:ℚ)^2/(T.trace + t)
def affineHi (N : ℕ) (t : ℚ) : ℚ := 2*N*(3.14159265358979323847:ℚ)^2/(T.trace - t)

theorem affine_box (k : SpectralIndex) (N : ℕ) (t : ℚ)
    (hn : SineCount.count (N-1) < k.val ∧ k.val ≤ SineCount.count N)
    (ht : 0 ≤ t) (h : T.discr ≤ t^2) (hp : t < T.trace) :
    Triangle.eigenvalue T.frame.triangle k ∈ Icc (T.affineLo N t : ℝ) (T.affineHi N t : ℝ) := by
  have hu := T.affine_spectrum k ht h hp
  dsimp only at hu
  have hn' : SineCount.radiusSq k.val = N := (SineCount.radiusSq_eq_iff k.property).mpr hn
  erw [hn'] at hu
  have ha : 0 < (T.trace:ℝ) - t := sub_pos.mpr (by exact_mod_cast hp)
  have hb : 0 < (T.trace:ℝ) + t := by linarith [show (0:ℝ) ≤ t by exact_mod_cast ht]
  have hl : ((3.14159265358979323846 : ℚ):ℝ) ≤ π := by
    exact_mod_cast Real.pi_gt_d20.le
  have hh : π ≤ ((3.14159265358979323847 : ℚ):ℝ) := by
    exact_mod_cast Real.pi_lt_d20.le
  unfold affineLo affineHi
  push_cast
  constructor
  · refine le_trans ?_ hu.1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hl 2) (by positivity)) hb.le
  · refine hu.2.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Real.pi_pos.le hh 2) (by positivity)) ha.le

end ShapeAnalysis.FEM.RatTriangle
