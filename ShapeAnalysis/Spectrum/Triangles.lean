import ShapeAnalysis.Spectrum.Comparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Shape optimization and inversion for the Dirichlet spectrum of open triangles. -/
noncomputable section
open Set SpectralGeometry
namespace ShapeAnalysis.Triangle

variable (T : Triangle) (k : SpectralIndex)

def domain : EuclideanDomain 2 :=
  ⟨by decide, ⟨region T, region_open T⟩, region_nonempty T, region_bounded T⟩

def eigenvalue : ℝ := SpecGeo.level (domain T) k

theorem eigenvalue_pos : 0 < eigenvalue T k := SpecGeo.level_pos _ _

theorem eigenvalue_invariant :
    InvariantOn univ congruence (fun U => eigenvalue U k) := by
  rintro A B _ _ ⟨e, he⟩
  have h := SpecGeo.level_similarity (domain B) (domain A)
    e.toContinuousAffineEquiv he zero_lt_one
    (fun v => by rw [one_mul]; exact e.linearIsometryEquiv.norm_map v) k
  simpa [eigenvalue] using h.symm

@[simp] theorem eigenvalue_reindex (σ : Equiv.Perm (Fin 3)) :
    eigenvalue (T.reindex σ) k = eigenvalue T k :=
  eigenvalue_invariant k (mem_univ _) (mem_univ _) (reindex_congruent T σ)

theorem eigenvalue_scale (c : ℝ) (hc : 0 < c) :
    eigenvalue (scale T c hc) k = eigenvalue T k / c ^ 2 := by
  apply SpecGeo.level_similarity _ _ (dilation c hc) (region_transform T _).symm hc
  intro v
  change ‖c • v‖ = _
  rw [norm_smul, Real.norm_of_nonneg hc.le]

theorem eigenvalue_normalize :
    eigenvalue (normalize T) k = area T * eigenvalue T k := by
  rw [normalize, eigenvalue_scale, unitFactor, inv_pow, Real.sq_sqrt (area_pos T).le,
    div_inv_eq_mul, mul_comm]

def similarity : Setoid Triangle := Setoid.comap normalize congruence

/-- An extremum at unit area gives the sharp scale-invariant inequality,
including the equality case for all triangles. -/
theorem minimize_area_mul (h : MinimizesUpTo unitArea congruence
    (fun U => eigenvalue U k) (normalize T)) :
    MinimizesUpTo univ similarity (fun U => area U * eigenvalue U k) T := by
  refine ⟨mem_univ _, isMinOn_iff.mpr ?_, ?_⟩
  · intro U _
    rw [← eigenvalue_normalize, ← eigenvalue_normalize]
    exact isMinOn_iff.mp h.minimal (normalize U) (normalize_mem U)
  · intro U _
    rw [← eigenvalue_normalize, ← eigenvalue_normalize]
    exact h.equality (normalize_mem U)

/-- One numbered eigenvalue recovers the positive dilation of a fixed triangle. -/
theorem recover_scale :
    Function.Injective (fun c : Set.Ioi (0 : ℝ) => eigenvalue (scale T c.val c.property) k) := by
  intro a b hab
  have ha : 0 < a.val := a.property
  have hb : 0 < b.val := b.property
  change eigenvalue (scale T a.val ha) k = eigenvalue (scale T b.val hb) k at hab
  rw [eigenvalue_scale, eigenvalue_scale] at hab
  apply Subtype.ext
  apply (sq_eq_sq₀ ha.le hb.le).mp
  exact (mul_left_cancel₀ (eigenvalue_pos T k).ne'
    ((div_eq_div_iff (by positivity) (by positivity)).mp hab)).symm

/-- The interval of scales (0,b] has a unique minimizing shape at b. -/
theorem minimize_on_scales (b : Set.Ioi (0 : ℝ)) :
    MinimizesUpTo (Set.Iic b) (Setoid.ker id)
      (fun a => eigenvalue (scale T a.val a.property) k) b := by
  refine minimizesUpTo_of_strict Set.self_mem_Iic (by
    intro x y _ _ he
    change x = y at he
    rw [he]) ?_
  intro a ha hn
  have hab : a.val < b.val := lt_of_le_of_ne (show a ≤ b from ha) (fun e => hn (Subtype.ext e))
  have hp : 0 < a.val := a.property
  have hq : 0 < b.val := b.property
  change eigenvalue (scale T b.val hq) k < eigenvalue (scale T a.val hp) k
  rw [eigenvalue_scale, eigenvalue_scale]
  exact div_lt_div_of_pos_left (eigenvalue_pos T k)
    (pow_pos hp _) (pow_lt_pow_left₀ hab hp.le (by decide))

/-- Along a dilation the shape derivative exists at every positive scale,
including at multiple levels. The values of f at nonpositive scales are irrelevant. -/
theorem dilation_derivative (f : ℝ → ℝ)
    (hf : ∀ c : ℝ, ∀ hc : 0 < c, f c = eigenvalue (scale T c hc) k)
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt f (-2 * eigenvalue (scale T b hb) k / b) b := by
  have hd := (hasDerivAt_const b (eigenvalue T k)).div ((hasDerivAt_id' b).pow 2) (by
    exact (pow_pos hb 2).ne')
  have he : f =ᶠ[nhds b] (fun _ => eigenvalue T k) / (fun x : ℝ => x^2) := by
    filter_upwards [lt_mem_nhds hb] with c hc
    exact (hf c hc).trans (eigenvalue_scale T k c hc)
  rw [eigenvalue_scale]
  convert! hd.congr_of_eventuallyEq he using 1
  simp
  field_simp

/-- One certificate for a reference triangle extends to an entire parameter set
via uniform bounds on the linear parts of the maps and their inverses. -/
theorem affine_enclosure_on {X : Type*} (S : Set X) (e : X → Plane ≃ᴬ[ℝ] Plane)
    {l u a b : ℝ} (hT : eigenvalue T k ∈ Set.Icc l u) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x ∈ S, ∀ v, ‖(e x).toAffineEquiv.linear v‖ ≤ a * ‖v‖)
    (hi : ∀ x ∈ S, ∀ v, ‖(e x).symm.toAffineEquiv.linear v‖ ≤ b * ‖v‖) :
    EnclosesOn S (fun x => eigenvalue (transform T (e x)) k) (l/a^2) (b^2*u) := by
  intro x hx
  let U := transform T (e x)
  have he : e x '' region T = region U := (region_transform T _).symm
  have h₁ : e x ⁻¹' region U ⊆ region T := by
    rw [← he, Set.preimage_image_eq _ (e x).injective]
  have h₂ : (e x).symm ⁻¹' region T ⊆ region U := by
    rw [← he]
    exact fun y hy => ⟨(e x).symm y, hy, (e x).apply_symm_apply y⟩
  constructor
  · apply (div_le_iff₀ (pow_pos ha 2)).mpr
    rw [mul_comm]
    exact hT.1.trans (SpecGeo.level_affine_le (domain U) (domain T) (e x) h₁ ha.le (h x hx) k)
  · exact (SpecGeo.level_affine_le (domain T) (domain U) (e x).symm h₂ hb (hi x hx) k).trans
      (mul_le_mul_of_nonneg_left hT.2 (sq_nonneg b))

end ShapeAnalysis.Triangle
