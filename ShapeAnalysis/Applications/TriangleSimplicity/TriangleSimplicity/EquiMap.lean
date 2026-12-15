import TriangleSimplicity.Metric

/-! Exact decomposition of the pullback metric. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

def back (x y : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v := point (v 0 - (x-1/2)/y*v 1) (h/y*v 1)
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

theorem back_inj (x y : ℝ) (hy : 0 < y) : Function.Injective (back x y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have a : v 0-(x-1/2)/y*v 1 = 0 := congrArg (· 0) hv
  have b : h/y*v 1 = 0 := congrArg (· 1) hv
  have c := (mul_eq_zero.mp b).resolve_left (div_pos hpos hy).ne'
  rw [c,mul_zero,sub_zero] at a
  ext i; fin_cases i
  · exact a
  · exact c

def toEqui (x y : ℝ) (hy : 0 < y) : Plane ≃ᴬ[ℝ] Plane :=
  (LinearEquiv.ofInjectiveEndo _ (back_inj x y hy)).toContinuousLinearEquiv.toContinuousAffineEquiv

theorem maps {T : Triangle} {x y : ℝ} (c : AtApex T x y) (hy : 0 < y) :
    toEqui x y hy '' region T = region E := by
  rw [← region_transform]
  have he : transform T (toEqui x y hy) = E := by
    apply Affine.Simplex.ext
    intro i
    change back x y (T.points i) = E.points i
    fin_cases i
    · change back x y (T.points 0) = E.points 0
      rw [c.right,apex.right]; ext r; fin_cases r <;> simp [back]
    · change back x y (T.points 1) = E.points 1
      rw [c.left,apex.left]; ext r; fin_cases r <;> simp [back]
    · change back x y (T.points 2) = E.points 2
      rw [c.apex,apex.apex]
      ext r; fin_cases r <;> simp [back,hy.ne']
  rw [he]

structure Direction (x y : ℝ) where
  a : ℝ
  b : ℝ
  unit : a^2+b^2 = 1
  first : Doublet.strain x y * a = Doublet.dev x y / Doublet.denom x y
  second : Doublet.strain x y * b = -2*h*(x-1/2) / Doublet.denom x y

open Doublet in
theorem direction {x y : ℝ} (hs : 0 < strain x y) : Nonempty (Direction x y) := by
  have hd : 0 < denom x y := by unfold denom; positivity
  refine ⟨⟨dev x y / denom x y / strain x y, -2*h*(x-1/2) / denom x y / strain x y,
    ?_,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne'⟩⟩
  have e : strain x y ^ 2 = ((dev x y)^2 + 3*(x-1/2)^2)/(denom x y)^2 := by
    rw [strain,div_pow,sq_sqrt (by positivity)]
  rw [div_pow,div_pow (-(2:ℝ)*h*(x-1/2)/denom x y),← add_div,div_eq_iff (by positivity),
    one_mul,e]
  field_simp
  ring_nf
  rw [hsq]
  ring

theorem pulled {x y : ℝ} (hy : 0 < y) (d : Direction x y) (L : Form) :
    ‖L.comp (toEqui x y hy).toContinuousAffineMap.contLinear‖^2 =
      Doublet.scale x y * (‖L‖^2 + Doublet.strain x y * shear d.a d.b (L (axis 0)) (L (axis 1))) := by
  have a : back x y (axis 0) = axis 0 := by ext i; fin_cases i <;> simp [back,axis]
  have b : back x y (axis 1) = (-(x-1/2)/y) • axis 0 + (h/y) • axis 1 := by
    ext i; fin_cases i <;> simp [back,axis]
    ring
  rw [norm_proj,norm_proj L]
  change (L (back x y (axis 0)))^2+(L (back x y (axis 1)))^2 = _
  rw [a,b,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,shear,
    mul_add (Doublet.strain x y),← mul_assoc,d.first,
    show Doublet.strain x y * (2*d.b*L (axis 0)*L (axis 1)) =
      2 * (Doublet.strain x y*d.b) * L (axis 0)*L (axis 1) by ring,d.second]
  have hd : 0 < Doublet.denom x y := by unfold Doublet.denom; positivity
  unfold Doublet.scale
  field_simp
  unfold Doublet.denom Doublet.dev
  ring_nf
  rw [hsq]
  ring

end TriangleSimplicity.Equi
