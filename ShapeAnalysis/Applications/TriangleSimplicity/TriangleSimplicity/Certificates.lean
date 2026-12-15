import TriangleSimplicity.Short
import ShapeAnalysis.Certificates.LDL
import ShapeAnalysis.Certificates.Dual
import ShapeAnalysis.Numerics.FEM.Ritz

/-! From conforming trial spaces and dual flux witnesses to the retained
grid. Both inertia counts are for explicit shifted matrices. -/
noncomputable section
namespace TriangleSimplicity.Certificates
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.Verified
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix

/-- A conforming upper bound needs only two nonnegative directions in
the shifted matrix. The factorization can have zero pivots. -/
structure Upper (T : Triangle) (u : ℝ) where
  n : ℕ
  size : 2 ≤ n
  P : Pencil n
  V : Conforming (domain T) P
  F : LDL n
  identity (i j) : (u • P.B - P.A) i j = (F.entry i j : ℝ)
  count : F.count ≤ n-2

/-- The dual certificate uses an independent mesh at the other corner.
The width loss is included in the continuum lower bound. -/
structure Lower (T : Triangle) (l : ℝ) where
  n : ℕ
  S : FEM.Cells (domain T) n
  h : ℝ
  c : ℝ
  width : S.Width h
  nonneg : 0 ≤ c
  pos : 0 < h^2+c
  loss : l * (h^2+c) ≤ 1
  flux : (Fin n → ℝ) →ₗ[ℝ] EuclideanGradL2 (domain T)
  balance (z w) : inner ℝ (flux z) (gradZero (domain T) w) =
    inner ℝ (S.load z) (valueZero (domain T) w)
  G : Reals n n
  gram (z) : ‖flux z‖^2 = z ⬝ᵥ G.mulVec z
  F : LDL n
  identity (i j) : (c • S.mass - G) i j = (F.entry i j : ℝ)
  count : F.count ≤ 2

theorem Upper.sound {T u} (C : Upper T u) : eigenvalue T 2 ≤ u := by
  refine C.V.upper ⟨1,C.size⟩ u ?_
  rw [C.F.inertia _ C.identity]
  exact C.count

theorem Lower.sound {T l} (C : Lower T l) : l ≤ eigenvalue T 3 := by
  refine ((le_div_iff₀ C.pos).mpr C.loss).trans
    (C.S.dual_lower C.width C.nonneg C.pos C.flux C.balance C.G C.gram 3 ?_)
  rw [C.F.inertia _ C.identity]
  exact Nat.lt_succ_of_le C.count

open Grid

/-- One actual apex witness per endpoint suffices. -/
def Cell (a b x w : ℕ) : Prop :=
  (∃ T : Triangle, AtApex T (coord x) (coord x * coord a) ∧
    0 < coord x * coord a ∧ Nonempty (Upper T (bound (upper w)))) ∧
  (∃ U : Triangle, AtApex U (coord (right w)) (coord (right w) * coord b) ∧
    0 < coord (right w) * coord b ∧ Nonempty (Lower U (bound (lower w))))

theorem cell_sound {a b x w : ℕ} (h : Cell a b x w) : Endpoints a b x w := by
  obtain ⟨⟨T,p,hp,⟨A⟩⟩,⟨U,q,hq,⟨B⟩⟩⟩ := h
  constructor
  · intro V r
    rw [(r.eq hp).trans (p.eq hp).symm]
    exact A.sound
  · intro V r
    rw [(r.eq hq).trans (q.eq hq).symm]
    exact B.sound

def Series (a b : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | n+1, x, w => Cell a b x w ∧ Series a b n (right w) (w / radix)

theorem series_sound {a b n x w : ℕ} (h : Series a b n x w) : RowBounds a b n x w := by
  induction n generalizing x w with
  | zero => trivial
  | succ n ih =>
    rw [Series] at h
    exact ⟨cell_sound h.1, ih h.2⟩

def Meshes : Prop := ∀ r ∈ rows.filter Doublet.retained,
  Series r.lo r.hi r.count r.first r.code

theorem main_of_meshes (meshes : Meshes) (localData : Doublet.Frames) : MainStatement :=
  Doublet.main_short (fun r hr => series_sound (meshes r hr)) localData

end TriangleSimplicity.Certificates
