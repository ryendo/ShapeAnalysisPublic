import TriangleSimplicity.EdgeCheck
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace TriangleSimplicity.Edge
variable {Ω : EuclideanDomain 2}

open Lattice Matrix Verified Intval2Lean
variable {n d : ℕ} (T : RatTriangle) (P : Numbering d n)

def upperQ (u : ℚ) := u • RatTriangle.mass P - T.stiffness P

theorem upper_scale (u : ℚ) :
    (u:ℝ) • (T.frame.p1Pencil P).B - (T.frame.p1Pencil P).A =
      area T.frame.triangle • RatTriangle.realMatrix (upperQ T P u) := by
  rw [T.stiffness_eq,T.mass_eq,smul_comm (u:ℝ),← smul_sub]
  congr 1
  ext i j
  simp [RatTriangle.realMatrix,upperQ]

theorem second {u : ℚ} (F : LDL n) (hk : F.count + 2 ≤ n)
    (ok : check (upperQ T P u) F) : eigenvalue T.frame.triangle 2 ≤ (u:ℝ) := by
  have hF : Indexed.negIndex (factors F) + 2 ≤ n := by
    rw [F.inertia (factors F) (fun _ _ => rfl)]
    exact hk
  obtain ⟨f,hf,he⟩ := trial_of_inertia (factors F) hF
  let W := T.frame.p1 P
  refine SpecGeo.upper_of_injection T.frame.dom (W.embed.comp f) (W.injective.comp hf)
    (by rw [Module.finrank_pi,Fintype.card_fin]; rfl) ?_
  intro x hx
  have hfx := (map_ne_zero_iff _ hf).mpr hx
  have hv := (map_ne_zero_iff _ (SpecGeo.Pullback.value_injective T.frame.dom)).mpr
    ((map_ne_zero_iff _ W.injective).mpr hfx)
  have h : 0 ≤ (f x) ⬝ᵥ ((u:ℝ) • (T.frame.p1Pencil P).B -
      (T.frame.p1Pencil P).A).mulVec (f x) := by
    rw [upper_scale,smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (area_pos _).le ((he x).trans (checked ok _ hfx).le)
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] at h
  change variationalRayleighQuotient (SpecGeo.problem T.frame.dom) (W.embed (f x)) ≤ _
  rw [SpecGeo.Pullback.quotient,div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)),
    W.mass,W.stiffness]
  exact h

def sideOK (h : ℚ) := decide (0 < h ∧ ∀ i j,
    (T.x i-T.x j)^2 + (T.y i-T.y j)^2 ≤ h^2)

theorem width {h : ℚ} (ht : sideOK T h) (i j) : ‖T.vertex i - T.vertex j‖ ≤ (h:ℝ) := by
  obtain ⟨hp,hs⟩ := of_decide_eq_true ht
  apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hp.le : (0:ℝ) ≤ h)).mp
  rw [norm_plane]
  change ((T.x i:ℝ)-T.x j)^2+((T.y i:ℝ)-T.y j)^2 ≤ (h:ℝ)^2
  exact_mod_cast hs i j

def lowerOK (E : Fin n → Link d) (h c l : ℚ) (F : LDL n) :=
  sideOK T h && decide (0 ≤ c ∧ l*((h/2^d)^2+c) ≤ 1 ∧ F.count + (4^d-2) ≤ n) &&
    check (matrixQ T c E) F

theorem lower_checked (E : Fin n → Link d) {h c l : ℚ} {F : LDL n}
    (ok : lowerOK T E h c l F) : (l:ℝ) ≤ eigenvalue T.frame.triangle 3 := by
  simp only [lowerOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hs,hc,hl,hk⟩,he⟩ := ok
  have hc' : 0 ≤ (c:ℝ) := by exact_mod_cast hc
  have hh : 0 < (h:ℝ) := by exact_mod_cast (of_decide_eq_true hs).1
  refine third T E (width T hs) hc' (by positivity) ?_ F hk he
  exact_mod_cast hl

end TriangleSimplicity.Edge
