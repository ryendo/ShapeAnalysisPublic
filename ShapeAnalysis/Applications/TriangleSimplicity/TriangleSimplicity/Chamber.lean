import TriangleSimplicity.Strain
import TriangleSimplicity.Transport
import ShapeAnalysis.Analysis.ContinuousData

/-! The equilateral triangle as a chamber for three ordered phases. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

def h := √3/2
theorem hpos : 0 < h := by unfold h; positivity
theorem hsq : h^2 = 3/4 := by rw [h,div_pow,sq_sqrt (by norm_num)]; norm_num

def E := triangle (1/2) h hpos
abbrev Ω := Triangle.domain E
abbrev X := ClosedDomain.Points Ω

theorem apex : AtApex E (1/2) h := triangle_apex _ _ _

def k := 2*π/3
def j := π/h
def z : Plane →L[ℝ] ℝ := k • px
def w : Plane →L[ℝ] ℝ := j • py
def A : Plane →L[ℝ] ℝ := z+w
def B : Plane →L[ℝ] ℝ := z-w
def C : Plane →L[ℝ] ℝ := (-2:ℝ) • z

theorem z_eq (q) : z q = k*q 0 := rfl
theorem w_eq (q) : w q = j*q 1 := rfl
theorem j_sq : j^2 = 3*k^2 := by
  rw [j,div_pow,hsq,k]; ring

theorem bary (q : Plane) :
    let b := fun i => E.frame.weight i q
    w q = π*b 2 ∧ 3*z q-w q = 2*π*b 0 ∧ 2*π-(3*z q+w q) = 2*π*b 1 := by
  intro b
  have ht : b 0 + b 1 + b 2 = 1 := by simpa only [Fin.sum_univ_three] using E.frame.total q
  have he : b 0 • E.points 0 + b 1 • E.points 1 + b 2 • E.points 2 = q := by
    have he := E.frame.reconstruct q
    rw [Fin.sum_univ_three] at he
    exact he
  rw [apex.right,apex.left,apex.apex] at he
  have h₀ := congrArg (fun t : Plane => t 0) he
  have h₁ := congrArg (fun t : Plane => t 1) he
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,point_zero,point_one,mul_zero,
    zero_add,add_zero,mul_one] at h₀ h₁
  have hw : w q = π*b 2 := by
    rw [w_eq,← h₁,j]; have := hpos; field_simp
  refine ⟨hw,?_⟩
  rw [hw,z_eq,k,← h₀]
  constructor
  · ring
  linear_combination -2*π*ht

theorem inside (q : Plane) : q ∈ region E ↔ 0 < w q ∧ w q < 3*z q ∧ 3*z q+w q < 2*π := by
  obtain ⟨e₁,e₂,e₃⟩ := bary q
  have hk := pi_pos
  have hp : 0 < 2*π := by positivity
  rw [← sub_pos (b := w q) (a := 3*z q),← sub_pos (b := 3*z q + w q) (a := 2*π),
    e₂,e₃,e₁,mul_pos_iff_of_pos_left hk,mul_pos_iff_of_pos_left hp,
    mul_pos_iff_of_pos_left hp]
  refine (E.frame.mem_region (x := q)).trans ?_
  exact ⟨fun f => ⟨f 2,f 0,f 1⟩,fun ⟨ha,hb,hc⟩ i => by fin_cases i <;> assumption⟩

theorem chamber {q : Plane} (hq : q ∈ closure (region E)) :
    0 ≤ w q ∧ w q ≤ 3*z q ∧ 3*z q+w q ≤ 2*π := by
  have hc : IsClosed {q | 0 ≤ w q ∧ w q ≤ 3*z q ∧ 3*z q+w q ≤ 2*π} :=
    (isClosed_le continuous_const w.continuous).inter
      ((isClosed_le w.continuous (continuous_const.mul z.continuous)).inter
        (isClosed_le ((continuous_const.mul z.continuous).add w.continuous) continuous_const))
  refine closure_minimal (s := region E) ?_ hc hq
  intro t ht
  obtain ⟨a,b,c⟩ := (inside t).mp ht
  exact ⟨a.le,b.le,c.le⟩

def base (q : Plane) := 4*sin (w q)*sin ((3*z q+w q)/2)*sin ((3*z q-w q)/2)

theorem base_smooth : ContDiff ℝ ∞ base := by unfold base; fun_prop

theorem positive (q : Plane) (hq : q ∈ region E) : 0 < base q := by
  obtain ⟨a,b,c⟩ := (inside q).mp hq
  refine mul_pos (mul_pos (mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi a (by linarith)))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem wall (q : Plane) (hq : q ∈ frontier (region E)) : base q = 0 := by
  obtain ⟨a,b,c⟩ := chamber hq.1
  rcases a.eq_or_lt with e|ha
  · simp [base,← e]
  rcases b.eq_or_lt with e|hb
  · simp [base,e]
  rcases c.eq_or_lt with e|hc
  · rw [base,e,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sin_pi]; ring
  exact (hq.2 (mem_interior_iff_mem_nhds.mpr
    ((isOpen_interior : IsOpen (region E)).mem_nhds ((inside q).mpr ⟨ha,hb,hc⟩)))).elim

def bubble : Bubble Ω := ⟨base,base_smooth,positive,wall⟩

end TriangleSimplicity.Equi
