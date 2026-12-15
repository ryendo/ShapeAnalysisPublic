import ShapeAnalysis.Spectrum.Triangles

/-! Remove precisely one scale parameter from the three-level inverse problem. -/
noncomputable section
open Set SpectralGeometry
namespace ShapeAnalysis.Triangle

theorem congruent_of_scale {A B : Triangle} {c : ℝ} (hc : 0 < c)
    (h : congruence.r (scale A c hc) (scale B c hc)) : congruence.r A B := by
  obtain ⟨e, he⟩ := h
  let s : Plane ≃ᴬ[ℝ] Plane := dilation c hc
  let f := (s.toAffineEquiv.trans e.toAffineEquiv).trans s.toAffineEquiv.symm
  have hf (v) : ‖f.linear v‖ = ‖v‖ := by
    have hnorm (w) : ‖s.toAffineEquiv.linear w‖ = c * ‖w‖ := by
      change ‖c • w‖ = _
      rw [norm_smul, Real.norm_of_nonneg hc.le]
    apply mul_left_cancel₀ hc.ne'
    rw [← hnorm, ← hnorm]
    change ‖s.toAffineEquiv.linear (s.toAffineEquiv.linear.symm
      (e.toAffineEquiv.linear (s.toAffineEquiv.linear v)))‖ = _
    rw [LinearEquiv.apply_symm_apply, e.norm_map]
  refine ⟨⟨f, hf⟩, ?_⟩
  change s.symm ∘ e ∘ s '' region A = region B
  refine Eq.trans (b := s.symm '' (e '' (s '' region A))) ?_ ?_
  · rw [Set.image_image, Set.image_image]
    rfl
  rw [scale, scale, region_transform, region_transform] at he
  change e '' (s '' region A) = s '' region B at he
  rw [he, Set.image_image]
  simp

def firstThree (T : Triangle) : ℝ × ℝ × ℝ :=
  (eigenvalue T 1, eigenvalue T 2, eigenvalue T 3)

def ratios (T : Triangle) : ℝ × ℝ :=
  (eigenvalue T 2 / eigenvalue T 1, eigenvalue T 3 / eigenvalue T 1)

def unitFirst : Set Triangle := {T | eigenvalue T 1 = 1}

def normalizeFirst (T : Triangle) : Triangle :=
  scale T (Real.sqrt (eigenvalue T 1)) (Real.sqrt_pos.mpr (eigenvalue_pos T 1))

theorem level_normalizeFirst (T : Triangle) (k : SpectralIndex) :
    eigenvalue (normalizeFirst T) k = eigenvalue T k / eigenvalue T 1 := by
  rw [normalizeFirst, eigenvalue_scale, Real.sq_sqrt (eigenvalue_pos T 1).le]

theorem normalizeFirst_mem (T : Triangle) : normalizeFirst T ∈ unitFirst := by
  exact (level_normalizeFirst T 1).trans (div_self (eigenvalue_pos T 1).ne')

@[simp] theorem ratios_normalizeFirst (T : Triangle) : ratios (normalizeFirst T) = ratios T := by
  have h : eigenvalue (normalizeFirst T) 1 = 1 := normalizeFirst_mem T
  rw [ratios, h, div_one, div_one, level_normalizeFirst, level_normalizeFirst]
  rfl

/-- The equivalence is unconditional. Either injectivity assertion still
requires a separate proof. -/
theorem firstThree_iff_ratios :
    IdentifiesOn univ congruence firstThree ↔ IdentifiesOn unitFirst congruence ratios := by
  constructor
  · intro h A B ha hb he
    change eigenvalue A 1 = 1 at ha
    change eigenvalue B 1 = 1 at hb
    rw [ratios, ratios, ha, hb, div_one, div_one, div_one, div_one] at he
    exact h (mem_univ A) (mem_univ B) (Prod.ext (ha.trans hb.symm) he)
  · intro h A B _ _ he
    have h1 : eigenvalue A 1 = eigenvalue B 1 := congrArg Prod.fst he
    have hr : ratios A = ratios B :=
      congrArg (fun z : ℝ × ℝ × ℝ => (z.2.1 / z.1, z.2.2 / z.1)) he
    have hn := h (normalizeFirst_mem A) (normalizeFirst_mem B) (by simpa using hr)
    have heq : normalizeFirst A = scale A (Real.sqrt (eigenvalue B 1))
        (Real.sqrt_pos.mpr (eigenvalue_pos B 1)) := by
      unfold normalizeFirst
      congr 1
      rw [h1]
    rw [heq, normalizeFirst] at hn
    exact congruent_of_scale _ hn

end ShapeAnalysis.Triangle
