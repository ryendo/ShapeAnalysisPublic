import ShapeAnalysis.Numerics.FEM.P1Spectrum
import ShapeAnalysis.Certificates.TriangleP1

/-! A quantitative duality estimate under a mesh-independent regularity hypothesis. -/
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean
open scoped ContDiff
open ShapeAnalysis.FEM.Lattice ShapeAnalysis.Verified
namespace ShapeAnalysis.FEM

namespace Frame
noncomputable section
variable (F : Frame)

/-- Loads for which the Poisson gradient has a smooth potential vanishing
on all three edges and the squared Hessian estimate has constant M. -/
def regularLoads (M : ℝ) : Set (EuclideanL2 F.dom) :=
  {g | ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ F.VanishesOnEdges f ∧
    (⇑(gradZero F.dom (SpecGeo.poisson F.dom g)) =ᵐ[F.dom.measure] fun x =>
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x)) ∧
    (∫ x, Cell.curvature f x ∂F.dom.measure) ≤ M * ‖g‖^2}

variable {d n : ℕ} {E : Numbering d n} {M D : ℝ}

/-- Interpolation of a dense family of Poisson solutions suffices, even
when the orthogonal residual itself has no smooth representative. -/
theorem p1_error_of_dense (hE : E.Full) (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D)
    (hM : 0 ≤ M) (hr : Dense (F.regularLoads M)) :
    (F.p1 E).ErrorBound (Real.sqrt (F.p1Cost D / 4^d * M)) := by
  intro w hw
  let K := F.p1Cost D / 4^d
  let C := Real.sqrt (K * M)
  have hk : 0 ≤ K := div_nonneg (F.p1Cost_nonneg D) (by positivity)
  let v := valueZero F.dom w
  let p := gradZero F.dom w
  let S := {g : EuclideanL2 F.dom | inner ℝ g v ≤ C * ‖g‖ * ‖p‖}
  have hs : IsClosed S := by unfold S; apply isClosed_le <;> fun_prop
  have hsub : F.regularLoads M ⊆ S := by
    rintro g ⟨f,hf,hb,hg,hh⟩
    let z := F.samples E f
    let u := gradZero F.dom (F.interpolate E z)
    let q := gradZero F.dom (SpecGeo.poisson F.dom g)
    have he : ‖u-q‖^2 ≤ K * (M * ‖g‖^2) :=
      (F.interpolation_sq hE hb hf hd hg).trans (mul_le_mul_of_nonneg_left hh hk)
    have hq : ‖q-u‖ ≤ C * ‖g‖ := by
      rw [norm_sub_rev]
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow,show C^2 = K * M from Real.sq_sqrt (mul_nonneg hk hM),mul_assoc]
      exact he
    have ho : inner ℝ u p = 0 := hw z
    have hp := ((le_abs_self _).trans (abs_real_inner_le_norm (q-u) p)).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    rw [inner_sub_left,ho,sub_zero] at hp
    exact (SpecGeo.poisson_spec F.dom g w).symm.trans_le hp
  have h : inner ℝ v v ≤ C * ‖v‖ * ‖p‖ := closure_minimal hsub hs (hr v)
  rw [real_inner_self_eq_norm_sq,sq,mul_comm C,mul_assoc] at h
  change ‖v‖ ≤ C * ‖p‖
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact le_of_mul_le_mul_left h hz

theorem reciprocal_rate (hE : E.Full) (hd : ∀ i j, ‖F.vertex i - F.vertex j‖ ≤ D)
    (hM : 0 ≤ M) (hr : Dense (F.regularLoads M)) (i : Fin n) :
    (SpecGeo.level F.dom (ordinal i))⁻¹ - ((F.p1Pencil E).values i)⁻¹ ∈
      Icc 0 (F.p1Cost D / 4^d * M) := by
  have h := (F.p1 E).reciprocal_error (F.p1_error_of_dense hE hd hM hr) i
  rwa [Real.sq_sqrt (mul_nonneg (div_nonneg (F.p1Cost_nonneg D) (by positivity)) hM)] at h

end
end Frame

namespace RatTriangle
variable (T : RatTriangle) {d n : ℕ} {E : Numbering d n}

/-- D bounds the squared edge lengths. M bounds the squared Hessian norm
relative to the squared load norm on the dense family. -/
def rateCost (d : ℕ) (D M : ℚ) := 3 * D^2 * (∑ i, T.energy i i) / 4^d * M

theorem rateCost_eq (d : ℕ) {D : ℚ} (hD : 0 ≤ D) (M : ℚ) :
    (T.rateCost d D M : ℝ) = T.frame.p1Cost (Real.sqrt D) / 4^d * M := by
  have hn (i) : ‖T.frame.normal i‖^2 = (T.energy i i : ℝ) := by
    rw [← real_inner_self_eq_norm_sq,T.inner_eq]
  have he : (Real.sqrt D)^4 = (D:ℝ)^2 := by
    rw [show 4 = 2 * 2 by decide,pow_mul,Real.sq_sqrt (by exact_mod_cast hD)]
  simp [rateCost,Frame.p1Cost,hn,he]

/-- Reuse a ranked interval, including one certified by the sparse LDL
checker. The dense-load premise remains explicit at the call site. -/
theorem rate_enclosure (hE : E.Full) {D M : ℚ}
    (hd : ∀ i j, T.lengthSq i j ≤ D) (hM : 0 ≤ M)
    (hr : Dense (T.frame.regularLoads M)) (i : Fin n) (b : Box) (hl : 0 ≤ b.lo)
    (hb : Indexed.RankedEigenvalue (T.frame.p1Pencil E).A (T.frame.p1Pencil E).B i b) :
    Triangle.eigenvalue T.frame.triangle (ordinal i) ∈
      Icc ((b.lo / (1 + b.lo * T.rateCost d D M) : ℚ) : ℝ) (b.hi : ℝ) := by
  let P := T.frame.p1Pencil E
  have hi := (Box.holds_iff_mem_Icc _ _).mp ((P.ranked_iff i b).mp hb)
  have hD : 0 ≤ D := le_trans (by simp [lengthSq]) (hd 0 0)
  have hM' : (0:ℝ) ≤ M := by exact_mod_cast hM
  have he := T.frame.p1_error_of_dense hE (T.diameter hd) hM' hr
  have h := (T.frame.p1 E).enclosure he i b (by exact_mod_cast hl)
    ((P.lower_iff i _).mpr hi.1) ((P.upper_iff i _).mpr hi.2)
  rw [Real.sq_sqrt (mul_nonneg (div_nonneg (T.frame.p1Cost_nonneg _) (by positivity)) hM'),
    ← T.rateCost_eq d hD M] at h
  push_cast
  exact h

end RatTriangle
end ShapeAnalysis.FEM
