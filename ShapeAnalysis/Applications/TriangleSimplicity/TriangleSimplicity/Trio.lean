import TriangleSimplicity.Rotation

/-! Construct a normalized reference basis from two quadratic identities. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open Collapse

def ip (v u : V E) := inner ℝ (valueZero Ω v) (valueZero Ω u)
abbrev sol (l : ℝ) := variationalSolutionSpace (SpecGeo.problem Ω) l

structure Trio (a b : ℝ) where
  g : V E
  u : V E
  v : V E
  sg : g ∈ sol Doublet.ground
  su : u ∈ sol Doublet.level
  sv : v ∈ sol Doublet.level
  mg : mass g = 1
  mu : mass u = 1
  mv : mass v = 1
  uv : ip u v = 0
  low (r t : ℝ) : bend a b (r • u + t • v) = Doublet.splitRate*(t^2-r^2)
  high (w : V E) : ip g w = 0 → ip u w = 0 → ip v w = 0 → 210 * mass w ≤ energy w

theorem pair_sol (r t) : pair r t ∈ sol Doublet.level := by
  rw [← f₂]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (solution false 2 1))
    (Submodule.smul_mem _ _ (solution true 2 1))

theorem trio (m : Moments) {a b : ℝ} (hab : a^2+b^2=1) : Nonempty (Trio a b) := by
  obtain ⟨s,t,e,hq⟩ := rotate hab
  let f := state false 1 1
  let l := ‖vec false 1 1‖⁻¹
  have hl : l ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr base_ne)
  have hw : 0 < weight := by unfold weight; have := hpos; positivity
  let c := (√weight)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  have h : weight*c^2 = 1 := by unfold c; rw [inv_pow,sq_sqrt hw.le,mul_inv_cancel₀ hw.ne']
  let u := pair (c*s) (c*t)
  let v := pair (-(c*t)) (c*s)
  have hu : mass u = 1 := by
    unfold u; rw [m.1]
    linear_combination weight*c^2*e + h
  have hv : mass v = 1 := by
    unfold v; rw [m.1]
    linear_combination weight*c^2*e + h
  have combo (r z : ℝ) : r • u + z • v = pair (c*(s*r-t*z)) (c*(t*r+s*z)) := by
    unfold u v pair; module
  refine ⟨⟨l • f,u,v,?_,pair_sol _ _,pair_sol _ _,?_,hu,hv,?_,?_,?_⟩⟩
  · rw [← f₁]
    exact Submodule.smul_mem _ _ (solution false 1 1)
  · simp only [mass,map_smul,f,value_eq,norm_smul,Real.norm_eq_abs,l,abs_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr base_ne),one_pow]
  · have hvu : mass (u+v) = 2 := by
      have he := combo 1 1
      rw [one_smul,one_smul] at he
      rw [he,m.1]
      linear_combination 2*weight*c^2*e + 2*h
    rw [mass,map_add,norm_add_sq_real,← mass,← mass,hu,hv] at hvu
    unfold ip; linarith
  · intro r z
    rw [combo,m.2]
    have k : ∀ i j : ℝ, quad a b (c*i) (c*j) = c^2*quad a b i j := by
      intros; unfold quad; ring
    rw [k,← mul_assoc,h,one_mul,hq]
  · intro w hg hu' hv'
    have he := Doublet.levels.2.2.2.2
    refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (complement w ?_ ?_ ?_)
    · rw [ip,map_smul,real_inner_smul_left] at hg
      rw [real_inner_comm,← value_eq]
      exact (mul_eq_zero.mp hg).resolve_left hl
    · simp only [ip,u,v,pair,map_add,map_smul,inner_add_left,real_inner_smul_left,value_eq] at hu' hv'
      rw [real_inner_comm]
      apply mul_left_cancel₀ hc
      linear_combination s*hu' - t*hv' - c*inner ℝ (vec false 2 1) (valueZero Ω w)*e
    · simp only [ip,u,v,pair,map_add,map_smul,inner_add_left,real_inner_smul_left,value_eq] at hu' hv'
      rw [real_inner_comm]
      apply mul_left_cancel₀ hc
      linear_combination t*hu' + s*hv' - c*inner ℝ (vec true 2 1) (valueZero Ω w)*e

end TriangleSimplicity.Equi
