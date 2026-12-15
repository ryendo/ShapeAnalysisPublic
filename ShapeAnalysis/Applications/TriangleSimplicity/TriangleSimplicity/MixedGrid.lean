import TriangleSimplicity.Rounding
import TriangleSimplicity.Example

/-! Non-square flux tests, a complete one-column check and the resulting grid theorem. -/
noncomputable section
namespace TriangleSimplicity.Certificates
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.Verified
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix

namespace Example
open ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference ShapeAnalysis.FEM.Frame

def oneColumn : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z := ![z 0,z 0,-2*z 0]
  map_add' := by intros; ext i; fin_cases i <;> simp; ring
  map_smul' := by intros; ext i; fin_cases i <;> simp; ring

def nullPivot : LDL 1 where
  support _ := ∅
  weight _ _ := 0
  pivot _ := 0

theorem oneGram (z : Fin 1 → ℝ) :
    (1/18:ℝ)*‖S.load (oneColumn z)‖^2 - ‖frame.flux (oneColumn z)‖^2 = 0 := by
  rw [fluxGram,gram,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← S.load_mass,load_eq,Fan.load_gram]
  simp [oneColumn,correction,Fan.r,Fan.M,mulVec,dotProduct,Fin.sum_univ_three,diagonal_apply]
  ring

def mixed : Mixed frame.triangle (18/325) where
  m := 3
  n := 1
  S := S
  h := Real.sqrt 18
  c := 1/18
  width := Fan.width
  nonneg := by norm_num
  pos := by positivity
  loss := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  flux := frame.flux.comp oneColumn
  load := oneColumn
  balance z w := by rw [load_eq]; exact frame.balance center _ w
  kernel z he _ _ := by
    ext i
    fin_cases i
    exact congrFun he 0
  F := nullPivot
  lower z := by
    rw [LinearMap.comp_apply,oneGram]
    simp [mulVec,dotProduct,nullPivot,LDL.entry]
  count := by decide +kernel

theorem one_lower : 18/325 ≤ Triangle.eigenvalue frame.triangle 3 := mixed.sound
theorem rounded_upper : Triangle.eigenvalue frame.triangle 2 ≤ 40/3 := primal.rounded.sound
end Example
end TriangleSimplicity.Certificates

namespace TriangleSimplicity.Prune
open ShapeAnalysis Grid Certificates

def MixedMesh (a b i j : ℕ) : Prop :=
  ∃ (L R : Triangle) (u l : ℝ), AtApex L (coord i) (coord i * coord a) ∧
    AtApex R (coord j) (coord j * coord b) ∧
    Nonempty (RoundedUpper L u) ∧ Nonempty (Mixed R l) ∧ u < l

theorem main_of_mixed (H : Batch MixedMesh) : MainStatement := by
  apply Prune.main
  intro r hr
  suffices ∀ n i w, Series MixedMesh r.lo r.hi n i w → Series Strict r.lo r.hi n i w from
    this _ _ _ (H r hr)
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro i w h
    rw [Series] at h ⊢
    refine ⟨fun e => ?_,ih _ _ h.2⟩
    obtain ⟨L,R,u,l,hl,hr,⟨a⟩,⟨b⟩,he⟩ := h.1 e
    exact ⟨L,R,hl,hr,lt_of_le_of_lt a.sound (he.trans_le b.sound)⟩

end TriangleSimplicity.Prune
