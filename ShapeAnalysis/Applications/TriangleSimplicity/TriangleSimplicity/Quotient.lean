import TriangleSimplicity.Alternant

/-! Every mode is a smooth multiple of the positive bubble. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

theorem factor (m n : ℕ) :
    ∃ g : Plane → ℂ, ContDiff ℝ ∞ g ∧ ∀ q, F m n q = (base q:ℂ)*g q := by
  match m,n with
  | 0,_ => exact ⟨fun _ => 0,contDiff_const,by simp⟩
  | _,0 => exact ⟨fun _ => 0,contDiff_const,by simp⟩
  | 1,1 => exact ⟨fun _ => 1,contDiff_const,by simp [ground]⟩
  | m+2,n+1 =>
    obtain ⟨a,ha,ea⟩ := factor (m+1) (n+1)
    obtain ⟨b,hb,eb⟩ := factor m (n+2)
    obtain ⟨c,hc,ec⟩ := factor (m+1) n
    refine ⟨fun q => tr q*a q - b q - c q,((tr_smooth.mul ha).sub hb).sub hc,fun q => ?_⟩
    have h := shift q m n
    rw [ea,eb,ec] at h
    linear_combination -h
  | 1,n+2 =>
    obtain ⟨a,ha,ea⟩ := factor 1 (n+1)
    obtain ⟨b,hb,eb⟩ := factor 2 n
    have hs : ContDiff ℝ ∞ (fun q => conj (tr q)) := Complex.conjCLE.contDiff.comp tr_smooth
    refine ⟨fun q => conj (tr q)*a q - b q,(hs.mul ha).sub hb,fun q => ?_⟩
    have h := shift' q 0 n
    rw [ea,eb,zero_left] at h
    linear_combination -h
termination_by m+n
decreasing_by all_goals omega

def part (r : Bool) : ℂ →L[ℝ] ℝ := if r then Complex.imCLM else Complex.reCLM
def mode (r : Bool) (m n : ℕ) (q : Plane) := part r (F m n q)
theorem smooth_mode (r m n) : ContDiff ℝ ∞ (mode r m n) :=
  (part r).contDiff.comp (F_smooth m n)
theorem real_factor (r m n) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ mode r m n = base*g := by
  obtain ⟨g,hg,e⟩ := factor m n
  refine ⟨fun q => part r (g q),(part r).contDiff.comp hg,?_⟩
  ext q
  rw [mode,e,← Complex.real_smul,map_smul]
  rfl

end TriangleSimplicity.Equi
