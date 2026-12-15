import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TriangleSimplicity.Agreement
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Gluing
open Collapse Ritz
variable {T : Triangle} {x y b : ℝ} {P : ℝ → ℝ} {f : Family}

def wideMass (P : ℝ → ℝ) (y l : ℝ) :=
  width y*l*y * ∫ t in (0:ℝ)..1, mSec P (width y) t

def wideEnergy (P : ℝ → ℝ) (y l : ℝ) :=
  y/(width y*l)*(∫ t in (0:ℝ)..1, xSec P (width y) t) +
    width y*l/y*(∫ t in (0:ℝ)..1, ySec P (width y) t)

def wingIntegral (x y b : ℝ) (F : Plane → ℝ) :=
  ∫ t in Ioi (0:ℝ), ∫ v : ℝ, F (pt x y b t v)

theorem split_integral (x : ℝ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hy : 0 < y)
    {F : Plane → ℝ} (hi : Integrable F) :
    (∫ q, F q) = l*y*wingIntegral x y (-l) F + r*y*wingIntegral x y r F := by
  let g := fun a : ℝ => ∫ v : ℝ, F (point a v)
  let k := fun a => g (x+a)
  have h (b : ℝ) : y * wingIntegral x y b F = ∫ t in Ioi (0:ℝ), k (b*t) := by
    unfold wingIntegral
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only [pt]
    rw [Measure.integral_comp_mul_left (fun v => F (point (x+b*t) v)) y,
      abs_of_pos (inv_pos.mpr hy),smul_eq_mul,mul_inv_cancel_left₀ hy.ne']
  rw [mul_assoc,mul_assoc r,h,h,Slices.plane_integral hi]
  have hk : Integrable k := (Slices.plane_integrable hi).comp_add_left x
  change (∫ a, g a) = _
  rw [← integral_add_left_eq_self g x]
  change (∫ a, k a) = _
  rw [← integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hk,compl_Iic]
  have h₁ := integral_comp_mul_left_Ioi' (fun z => k (-z)) 0 hl
  have h₂ := integral_comp_mul_left_Ioi' k 0 hr
  rw [mul_zero,integral_comp_neg_Ioi,neg_zero,smul_eq_mul] at h₁
  rw [mul_zero,smul_eq_mul] at h₂
  simp only [neg_mul]
  exact congrArg₂ (· + ·) h₁.symm h₂.symm

private theorem truncate {g h : ℝ → ℝ} (he : ∀ t ∈ Ioo (0:ℝ) 1, g t = h t)
    (hz : ∀ t, 1 < t → g t = 0) : (∫ t in Ioi (0:ℝ), g t) = ∫ t in (0:ℝ)..1, h t := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_indicator measurableSet_Ioi]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0:ℝ) 1) (by
    intro t ht
    by_cases h₀ : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from h₀)]
      exact hz t (lt_of_not_ge fun h => ht ⟨h₀,h⟩)
    exact indicator_of_notMem h₀ _)]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht =>
    (indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht.1) g).trans (he t ht))

def Fields (f : Family) (a : Plane → ℝ) (D : Plane → Plane →L[ℝ] ℝ) : Prop :=
  ∀ q g, Stable f q g → a q = g q ∧ D q = fderiv ℝ g q

variable {a : Plane → ℝ} {D : Plane → Plane →L[ℝ] ℝ}

theorem Fields.vanish (h : Fields f a D) {q : Plane}
    (hz : Stable f q (fun _ => 0)) : a q = 0 ∧ D q = 0 := by
  simpa using h q _ hz

theorem coordinate (hf : Good T f) (h : Fields f a D) (s : Side f x y b P)
    (hy : 0 < y) {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) (height (width y) t)) :
    let q := pt x y b t v
    a q = waveTrial P (width y) t v ∧
    ‖D q‖^2 = (_root_.deriv (fun u => waveTrial P (width y) u v) t)^2 / b^2 +
      (_root_.deriv (waveTrial P (width y) t) v)^2 / y^2 := by
  let q := pt x y b t v
  let g := fun z => waveTrial P (width y) (coord x b z) (Vt y z)
  have he : Stable f q g := s.interior t v ht hv
  obtain ⟨n,hn⟩ := he.exists
  have hg := (hf.df n q).congr_of_eventuallyEq hn.symm
  have hd := hg.differentiableAt.hasFDerivAt
  have eq (u w) : g (pt x y b u w) = waveTrial P (width y) u w := by
    simp only [g,coord_pt _ _ s.nz,v_pt _ _ hy]
  have e₁ : HasDerivAt (fun u => pt x y b u v) (b • axis 0) t := by
    have e : (fun u => pt x y b u v) = fun u => point x (y*v) + (b*u) • axis 0 := by
      ext u i; fin_cases i <;> simp [pt,axis]
    rw [e]
    simpa using ((((hasDerivAt_id' t).const_mul b).smul_const (axis 0)).const_add (point x (y*v)))
  have e₂ : HasDerivAt (pt x y b t) (y • axis 1) v := by
    have e : pt x y b t = fun w => point (x+b*t) 0 + (y*w) • axis 1 := by
      ext w i; fin_cases i <;> simp [pt,axis]
    rw [e]
    simpa using ((((hasDerivAt_id' v).const_mul y).smul_const (axis 1)).const_add (point (x+b*t) 0))
  have hx : _root_.deriv (fun u => waveTrial P (width y) u v) t = b*D q (axis 0) := by
    rw [(h q _ he).2]
    simpa only [Function.comp_def,eq,map_smul,smul_eq_mul] using (hd.comp_hasDerivAt t e₁).deriv
  have hv' : _root_.deriv (waveTrial P (width y) t) v = y*D q (axis 1) := by
    rw [(h q _ he).2]
    simpa only [Function.comp_def,eq,map_smul,smul_eq_mul] using (hd.comp_hasDerivAt v e₂).deriv
  refine ⟨(h q _ he).1.trans (eq t v),?_⟩
  rw [hx,hv',Reference.norm_proj,mul_pow,mul_pow]
  have := s.nz
  field_simp
  rfl

private theorem wing_eq (s : Side f x y b P) (hy : 0 < y)
    {F : Plane → ℝ} {G : ℝ → ℝ → ℝ}
    (hz : ∀ q, Stable f q (fun _ => 0) → F q = 0)
    (he : ∀ t v : ℝ, t ∈ Ioo (0:ℝ) 1 → v ∈ Ioo (0:ℝ) (height (width y) t) →
      F (pt x y b t v) = G t v) :
    wingIntegral x y b F = ∫ t in (0:ℝ)..1, ∫ v in (0:ℝ)..height (width y) t, G t v := by
  apply truncate
  · intro t ht
    have hh := height_pos_wide (width_pos hy) (width_bound hy) (Ioo_subset_Icc_self ht)
    rw [intervalIntegral.integral_of_le hh.le,← setIntegral_congr_set Ioo_ae_eq_Ioc]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo (0:ℝ) (height (width y) t)) (fun v hv => hz _ (s.outside t v ht.1 hv))]
    exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => he t v ht hv)
  intro t ht
  simp only [show ∀ v, F (pt x y b t v) = 0 from fun v => hz _ (s.distant t v ht),integral_zero]

theorem side_mass (hf : Good T f) (h : Fields f a D) (s : Side f x y b P)
    (hy : 0 < y) {l : ℝ} :
    width y*l*y*wingIntegral x y b (fun z => a z^2) = wideMass P y l := by
  unfold wideMass
  congr 1
  apply wing_eq (G := fun t v => waveTrial P (width y) t v^2) s hy
  · intro q hq; simp [(h.vanish hq).1]
  intro t v ht hv; exact congrArg (· ^ 2) (coordinate hf h s hy ht hv).1

theorem side_energy (hf : Good T f) (h : Fields f a D) (s : Side f x y b P)
    (hy : 0 < y) {l : ℝ} (hb : |b| = width y*l)
    (hp : Differentiable ℝ P) (hc : Continuous (_root_.deriv P)) :
    width y*l*y*wingIntegral x y b (fun z => ‖D z‖^2) = wideEnergy P y l := by
  let d := width y
  let X (t v : ℝ) := (_root_.deriv (fun u => waveTrial P d u v) t)^2
  let Y (t v : ℝ) := (_root_.deriv (waveTrial P d t) v)^2
  have ee := wing_eq s hy (F := fun z => ‖D z‖^2)
    (G := fun t v => X t v / b^2 + Y t v / y^2)
    (fun q hq => by simp [(h.vanish hq).2]) (fun _ _ ht hv => (coordinate hf h s hy ht hv).2)
  have hd := width_pos hy
  have hh := width_bound hy
  have eg : wingIntegral x y b (fun z => ‖D z‖^2) =
      ∫ t in (0:ℝ)..1, xSec P d t/b^2 + ySec P d t/y^2 := by
    rw [ee]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have he := height_pos_wide hd hh ht
    have hx : Continuous (X t) := by
      have e : X t = fun v => Fibre.horizontal (P t) (_root_.deriv P t) (height d t) (-2*d) v ^ 2 := by
        ext v; exact congrArg (· ^ 2) (Fibre.wave_x (hp t).hasDerivAt (change_height d t) he v).deriv
      rw [e]
      unfold Fibre.horizontal Fibre.pack
      have := Fibre.dilate_cont
      have := Fibre.mode_cont.continuous
      fun_prop
    have hv : Continuous (Y t) := by
      have e : Y t = fun v => Fibre.transverse (P t) (height d t) v ^ 2 := by
        ext v; exact congrArg (· ^ 2) (Fibre.wave_v _ _ _).deriv
      rw [e]
      unfold Fibre.transverse Fibre.pack
      have := Fibre.dcont
      fun_prop
    dsimp only
    erw [intervalIntegral.integral_add ((hx.intervalIntegrable _ _).div_const _)
      ((hv.intervalIntegrable _ _).div_const _),intervalIntegral.integral_div,
      intervalIntegral.integral_div]
    rfl
  obtain ⟨_,hx,hy'⟩ := sections_wide hd hh hp hc
  rw [eg,wideEnergy]
  erw [intervalIntegral.integral_add (hx.div_const _) (hy'.div_const _),
    intervalIntegral.integral_div,intervalIntegral.integral_div,← sq_abs b,hb]
  have hpos := (abs_pos.mpr s.nz).trans_eq hb
  have hl := pos_of_mul_pos_right hpos hd.le
  field_simp

end TriangleSimplicity.Gluing
