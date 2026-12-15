import TriangleSimplicity.BandEnergy
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open SpectralGeometry SpectralGeometry.Sobolev Gluing Collapse Ritz
variable {T : Triangle} {x y : ℝ} {S : Spec}

theorem joined_shape {a : Patch} (ha : good S a) (u v : ℝ) :
    Gluing.Joined (shape a.left u v) (shape a.right u v) := by
  simp only [good,Bool.and_eq_true] at ha
  obtain ⟨_,_,e₁,d₁,t₁⟩ := joins ha.1.1.1.1
  obtain ⟨_,_,e₂,d₂,t₂⟩ := joins ha.1.1.1.2
  constructor
  · simp [shape_eval,blend,e₁,e₂]
  · simp [shape_eval,blend,d₁,d₂]
  simp only [shape_eval,blend,t₁,t₂]

def family (x y : ℝ) (a : Patch) (u v : ℝ) :=
  approx x y (shape a.left u v) (shape a.right u v)

theorem family_linear (x y : ℝ) (a : Patch) (u v : ℝ) :
    (fun n q => u*family x y a 1 0 n q + v*family x y a 0 1 n q) =
      family x y a u v := by
  funext n q
  simp only [family,approx,amplitude,Fibre.wave,Fibre.pack,shape,blend]
  ring

private theorem realize (p : Chart T x y) {a : Patch} (ha : good S a) :
    ∃ J : (ℝ × ℝ) →ₗ[ℝ] Collapse.V T, ∀ z,
      let P := shape a.left z.1 z.2
      let Q := shape a.right z.1 z.2
      mass (J z) = wideMass P y (left x) + wideMass Q y (right x) ∧
      energy (J z) = wideEnergy P y (left x) + wideEnergy Q y (right x) := by
  have hg (u v : ℝ) : Good T (family x y a u v) :=
    good_approx T x y (regular _ _ _) (regular _ _ _)
  have hm (u v : ℝ) := (hg u v).realize (supported p (joined_shape ha u v))
  obtain ⟨f,hf⟩ := hm 1 0
  obtain ⟨g,hg'⟩ := hm 0 1
  let J : (ℝ × ℝ) →ₗ[ℝ] Collapse.V T := {
    toFun z := z.1 • f + z.2 • g
    map_add' := by intro z w; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
    map_smul' := by intro c z; simp [smul_add,mul_smul] }
  refine ⟨J,?_⟩
  intro z
  have h := Represents.linear (hg 1 0) (hg 0 1) hf hg' z.1 z.2
  rw [family_linear] at h
  exact evaluate_wide p (joined_shape ha z.1 z.2) (regular _ _ _) (regular _ _ _) h

theorem second (p : Chart T x y) (ht : 0.0262 < y) (hd : Active S (delta y))
    {ps : List Patch} (ok : spans S 0 ps) : eigenvalue T 2 ≤ threshold y S.U := by
  have h₁ : 0 ≤ 2*x-1 := by linarith [p.half]
  have h₂ : 2*x-1 < 1 := by linarith [p.lt_one]
  obtain ⟨q,_,hq,hl,hu⟩ := find_patch ok (t := 64*(2*x-1)) (by norm_num; linarith) (by linarith)
  obtain ⟨J,hJ⟩ := realize p hq
  have hi : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z h0
    have h := (hJ z).1
    rw [h0,show mass (0 : Collapse.V T) = 0 by simp [mass]] at h
    have hz := mass_zero_wide p.height ht (lp p) (rp p)
      (regular (q.left.map coat) z.1 z.2).continuous h.symm
    obtain ⟨a,b⟩ := rank hq hz
    exact Prod.ext a b
  refine SpecGeo.upper_of_injection (domain T) J hi ?_ ?_
  · rw [Module.finrank_prod]; norm_num
  intro z hz
  have hn := (map_ne_zero_iff J hi).mpr hz
  have hm : 0 < mass (J z) := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (SpecGeo.Pullback.value_injective _)).mpr hn))
  rw [← undo p.height (variationalRayleighQuotient _ _), (threshold_mono p.height).le_iff_le,
    shift_quotient _ hn, div_le_iff₀ hm,shiftedForm,(hJ z).1,(hJ z).2]
  apply le_of_mul_le_mul_left _ hd.pos
  have e := bound hd h₁ h₂ hq hl hu z.1 z.2
  have e' := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 3/8*y by have := p.height; positivity) e
  have a := physical q.left z.1 z.2 p.height ht (lp p) S
  have b := physical q.right z.1 z.2 p.height ht (rp p) S
  dsimp only [left,right] at a b ⊢
  linarith only [e',a,b]

end TriangleSimplicity.Band
