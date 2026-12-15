import ShapeAnalysis.Certificates.PolynomialCluster
import ShapeAnalysis.Numerics.FEM.PolynomialGradient
import ShapeAnalysis.Variation.RateError
import Intval2Lean.Scalar

/-! Rational enclosures of the derivative of a simple Dirichlet level. -/
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean
namespace ShapeAnalysis

structure Triangle.Reading where
  value : Box
  rates : Fin 2 → Box

def Triangle.Reading.Holds (R : Triangle.Reading) (T : Triangle) (k : SpectralIndex) : Prop :=
  R.value.Holds (T.eigenvalue k) ∧
  DifferentiableAt ℝ (fun z => (T.vary z).eigenvalue k) 0 ∧
  ∀ j, (R.rates j).Holds (T.slope k j)

namespace FEM.Reference.Poly.Family
variable {n : ℕ} {F : Family n} {T : RatTriangle} {G : Gradient}

def rate (G : Gradient) (mass N : ℤ) : ℚ :=
  -(2*N)/((G.s:ℚ)^2 * mass)

set_option maxHeartbeats 600000 in
theorem certify_rates (h : F.Valid T) (i : Fin n) (k : SpectralIndex)
    {a b : ℝ} {l U δ : ℚ} (η : ℚ) (N : Fin 2 → ℤ) (R : Triangle.Reading)
    (iso : SpecGeo.IsolatedLevel T.frame.dom k a b)
    (hproj : F.Approximates T i k δ)
    (hlevel : T.frame.triangle.eigenvalue k ∈ Ioo (l:ℝ) (U:ℝ))
    (hG : G.valid T)
    (hfit : ∀ j, fits F.d (G.apply j (F.field i)))
    (hN : ∀ j, gram F.d (G.apply j (F.field i)) (G.apply 1 (F.field i)) = N j)
    (hr : 0 < (F.table i i).mass ∧ ((F.table i i).energy:ℚ) ≤ U*(F.table i i).mass ∧
      0 ≤ η ∧ 16*U*(U-l + 2*U*δ^2) ≤ η^2)
    (hrv : R.value.lo ≤ l ∧ U ≤ R.value.hi)
    (hrs : ∀ j, (R.rates j).lo ≤ rate G (F.table i i).mass (N j) - η ∧
      rate G (F.table i i).mass (N j) + η ≤ (R.rates j).hi) :
    R.Holds T.frame.triangle k := by
  obtain ⟨x,g,he,hx,hg⟩ := T.poly_solution h.operator (F.q i)
  obtain ⟨hd,v,hv,hv',hp⟩ := hproj
  have hvx : v = valueZero T.frame.dom x := Lp.ext (hv'.trans hx.symm)
  subst v
  have hs : (0:ℝ) < scale F.d := by unfold scale; positivity
  have hm := T.scaled_inner (h.degrees i).1 (h.degrees i).1 hx hx
  have he' := T.scaled_inner (h.degrees i).2 (h.degrees i).1 hg hx
  have hM : gram F.d (F.field i) (F.field i) = (F.table i i).mass :=
    congrArg Moments.mass (h.integrals i i le_rfl)
  have hE : gram F.d (F.load i) (F.field i) = (F.table i i).energy :=
    congrArg Moments.energy (h.integrals i i le_rfl)
  rw [real_inner_self_eq_norm_sq,hM] at hm
  rw [← he x,real_inner_self_eq_norm_sq,hE] at he'
  have heU : ‖gradZero T.frame.dom x‖^2 ≤ (U:ℝ) * ‖valueZero T.frame.dom x‖^2 := by
    apply le_of_mul_le_mul_left _ hs
    rw [he',mul_left_comm _ (U:ℝ),hm,mul_left_comm (U:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2.1) (SpecGeo.Pullback.jac_pos _).le
  obtain ⟨u,hu,hu'⟩ := SpecGeo.rate_error (x := x) (η := (η:ℝ)) hd hv hp
    hlevel.1.le hlevel.2.le heU (by exact_mod_cast hr.2.2.1) (by exact_mod_cast hr.2.2.2)
  refine ⟨⟨le_trans (by exact_mod_cast hrv.1) hlevel.1.le,
    le_trans hlevel.2.le (by exact_mod_cast hrv.2)⟩,
    (Triangle.vary_derivative (T := T.frame.triangle) iso hu).differentiableAt,?_⟩
  intro j
  have hj := T.scaled_inner (hfit j) (hfit 1)
    (Gradient.component hG j F.op.s (F.q i) hx) (Gradient.component hG 1 F.op.s (F.q i) hx)
  rw [real_inner_smul_left,real_inner_smul_right,hN] at hj
  have hvn := norm_ne_zero_iff.mpr hv
  have hMpos : (0:ℝ) < (F.table i i).mass := by exact_mod_cast hr.1
  have hc : (0:ℝ) < G.s := by exact_mod_cast hG.1
  have hf : SpecGeo.affineRate x (Triangle.velocity (axis j)) / ‖valueZero T.frame.dom x‖^2 =
      (rate G (F.table i i).mass (N j) : ℝ) := by
    rw [SpecGeo.affineRate_axis,rate]
    push_cast
    apply (div_eq_div_iff (pow_ne_zero _ hvn) (by positivity)).mpr
    apply mul_left_cancel₀ hs.ne'
    linear_combination -2*((F.table i i).mass:ℝ)*hj + 2*(N j:ℝ)*hm
  have ha := abs_le.mp (hu' _ (Triangle.velocity_axis j))
  rw [hf,← Triangle.slope_eq (T := T.frame.triangle) iso hu] at ha
  have hb : ((R.rates j).lo:ℝ) ≤ (rate G (F.table i i).mass (N j):ℝ) - η := by
    exact_mod_cast (hrs j).1
  refine ⟨hb.trans ?_,?_⟩
  · linarith [ha.1]
  · exact le_trans (sub_le_iff_le_add'.mp ha.2) (by exact_mod_cast (hrs j).2)

end FEM.Reference.Poly.Family
end ShapeAnalysis
