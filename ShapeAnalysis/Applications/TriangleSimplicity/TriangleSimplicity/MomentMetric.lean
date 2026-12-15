import TriangleSimplicity.EquiGap

/-! Pull back to one Sobolev space. The form multiplied by the squared
height is affine in x and z = x²+y². -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

abbrev State := Collapse.V E

def form (x z : ℝ) (u : State) :=
  ((z-x+1)*energy u + (z-x-1/2)*bend 1 0 u -
    2*h*(x-1/2)*bend 0 1 u)/2

theorem expand (a b : ℝ) (u : State) :
    bend a b u = a*bend 1 0 u + b*bend 0 1 u := by
  have e : reflect a b = a • reflect 1 0 + b • reflect 0 1 := by
    ext v i; fin_cases i <;> simp [reflect]; ring
  let g := gradZero Ω u
  have he : (reflect a b).compLpL 2 Ω.measure g =
      a • (reflect 1 0).compLpL 2 Ω.measure g + b • (reflect 0 1).compLpL 2 Ω.measure g := by
    apply Lp.ext
    filter_upwards [(reflect a b).coeFn_compLpL g,(reflect 1 0).coeFn_compLpL g,
      (reflect 0 1).coeFn_compLpL g,
      Lp.coeFn_add (a • (reflect 1 0).compLpL 2 Ω.measure g)
        (b • (reflect 0 1).compLpL 2 Ω.measure g),
      Lp.coeFn_smul a ((reflect 1 0).compLpL 2 Ω.measure g),
      Lp.coeFn_smul b ((reflect 0 1).compLpL 2 Ω.measure g)] with v ha hb hc hd he hf
    rw [ha,hd,Pi.add_apply,he,hf,Pi.smul_apply,Pi.smul_apply,hb,hc,e]
    rfl
  unfold bend
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem transport {T x y} (p : Chart T x y) :
    ∃ f : State ≃ₗ[ℝ] Collapse.V T, (∀ u, mass (f u) = mass u) ∧
      ∀ u, y^2 * energy (f u) = form x (x^2+y^2) u := by
  have hp := Doublet.strain_pos p
  have hd : 0 < Doublet.denom x y := by unfold Doublet.denom; positivity
  obtain ⟨d⟩ := direction hp
  obtain ⟨f,hf,he⟩ := transplant p.toAtApex p.height d
  refine ⟨f,hf,fun u => ?_⟩
  have hy := p.height
  rw [he,expand,mul_add (Doublet.strain x y),← mul_assoc (Doublet.strain x y) d.a,d.first,
    ← mul_assoc (Doublet.strain x y) d.b,d.second,Doublet.scale,form]
  field_simp
  unfold Doublet.denom Doublet.dev
  ring

structure Space where
  trial : (ℝ × ℝ) →ₗ[ℝ] State
  inj : Function.Injective trial
  cut : State →ₗ[ℝ] ℝ × ℝ

def Vertex (s : Space) (x z t : ℝ) : Prop :=
  (∀ v, form x z (s.trial v) ≤ (t-0.05)*mass (s.trial v)) ∧
  (∀ w, s.cut w = 0 → t*mass w ≤ form x z w)

theorem sandwich {s : Space} {T x y t} (p : Chart T x y)
    (e : Vertex s x (x^2+y^2) t) :
    eigenvalue T 2 ≤ (t-0.05)/y^2 ∧ t/y^2 ≤ eigenvalue T 3 := by
  obtain ⟨f,hf,he⟩ := transport p
  have hy := sq_pos_of_pos p.height
  have h₂ : eigenvalue T 2 ≤ (t-0.05)/y^2 := by
    let J := f.toLinearMap.comp s.trial
    have hi : Function.Injective J := f.injective.comp s.inj
    refine SpecGeo.upper_of_injection (domain T) J hi ?_ ?_
    · rw [Module.finrank_prod]; norm_num
    intro v hv
    apply Doublet.quot_le ((map_ne_zero_iff _ hi).mpr hv)
    change energy (f (s.trial v)) ≤ _ * mass (f (s.trial v))
    rw [hf,div_mul_eq_mul_div,le_div_iff₀ hy,mul_comm,he]
    exact e.1 v
  have h₃ : t/y^2 ≤ eigenvalue T 3 := by
    refine Doublet.lower_kernel (s.cut.comp f.symm.toLinearMap) ?_ ?_
    · rw [Module.finrank_prod]; norm_num
    intro u hu
    rw [div_mul_eq_mul_div,div_le_iff₀ hy,mul_comm (energy u)]
    simpa only [← he,← hf (f.symm u),f.apply_symm_apply] using e.2 (f.symm u) hu
  exact ⟨h₂,h₃⟩

end TriangleSimplicity.Moments
