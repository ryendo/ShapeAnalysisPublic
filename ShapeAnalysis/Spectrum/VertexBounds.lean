import ShapeAnalysis.Numerics.FEM.RationalP1
import ShapeAnalysis.Spectrum.Triangles
import Intval2Lean.Scalar

/-! Uniform spectral enclosures under independent vertex displacements. -/
noncomputable section
open Set SpectralGeometry Intval2Lean
namespace ShapeAnalysis.FEM
namespace Frame
variable (F : Frame) (U : Triangle)

private def move : Plane →ᵃ[ℝ] Plane where
  toFun x := x + ∑ i, F.weight i x • (U.points i - F.vertex i)
  linear := LinearMap.id + ∑ i, (F.weight i).linear.smulRight (U.points i - F.vertex i)
  map_vadd' x v := by
    simp only [AffineMap.map_vadd]
    simp [add_smul, Finset.sum_add_distrib, LinearMap.sum_apply]
    abel

private theorem movement {r : Fin 3 → ℝ} {δ : ℝ}
    (hu : ∀ i, ‖U.points i - F.vertex i‖ ≤ r i) (hd : ∑ i, ‖F.normal i‖ * r i ≤ δ)
    (v : Plane) : ‖(F.move U).linear v - v‖ ≤ δ * ‖v‖ := by
  simp only [move, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hd (norm_nonneg v)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, mul_right_comm _ (r i), normal, LinearIsometryEquiv.norm_map]
  exact mul_le_mul ((F.covector i).le_opNorm v) (hu i) (norm_nonneg _) (by positivity)

private theorem transport {r : Fin 3 → ℝ} {δ : ℝ}
    (hu : ∀ i, ‖U.points i - F.vertex i‖ ≤ r i) (hd : ∑ i, ‖F.normal i‖ * r i ≤ δ)
    (hδ : δ < 1) :
    ∃ e : Plane ≃ᴬ[ℝ] Plane, F.triangle.transform e = U ∧
      (∀ v, ‖e.toAffineEquiv.linear v‖ ≤ (1+δ) * ‖v‖) ∧
      ∀ v, ‖e.symm.toAffineEquiv.linear v‖ ≤ (1-δ)⁻¹ * ‖v‖ := by
  have low (v : Plane) : (1-δ) * ‖v‖ ≤ ‖(F.move U).linear v‖ := by
    have hn := norm_le_norm_sub_add v ((F.move U).linear v)
    rw [norm_sub_rev] at hn
    linarith [F.movement U hu hd v]
  have inj : Function.Injective (F.move U).linear := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := low v
    rw [hv,norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by linarith))
  let e := AffineEquiv.toContinuousAffineEquiv (AffineEquiv.ofBijective
    ⟨(F.move U).linear_injective_iff.mp inj, (F.move U).linear_surjective_iff.mp
      (LinearMap.injective_iff_surjective.mp inj)⟩)
  refine ⟨e, ?_, ?_, ?_⟩
  · apply Affine.Simplex.ext
    intro i
    change F.move U (F.vertex i) = U.points i
    simp [move, F.node]
  · intro v
    change ‖(F.move U).linear v‖ ≤ _
    linarith [norm_le_norm_sub_add ((F.move U).linear v) v, F.movement U hu hd v]
  · intro v
    change ‖e.toAffineEquiv.linear.symm v‖ ≤ _
    rw [le_inv_mul_iff₀ (by linarith : 0 < 1-δ)]
    have h : ∀ w, (1-δ) * ‖w‖ ≤ ‖e.toAffineEquiv.linear w‖ := low
    simpa using h (e.toAffineEquiv.linear.symm v)

/-- Each vertex has its own error radius. One distortion estimate works
simultaneously for all ranks, including multiple eigenvalues. -/
theorem vertex_enclosure {r : Fin 3 → ℝ} {δ : ℝ}
    (hu : ∀ i, ‖U.points i - F.vertex i‖ ≤ r i) (hd : ∑ i, ‖F.normal i‖ * r i ≤ δ)
    (hδ : δ < 1) (k : SpectralIndex) {l u : ℝ}
    (hT : F.triangle.eigenvalue k ∈ Icc l u) :
    U.eigenvalue k ∈ Icc (l/(1+δ)^2) (u/(1-δ)^2) := by
  have hn : 0 ≤ δ := le_trans (Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hu i))) hd
  obtain ⟨e, he, h, hi⟩ := F.transport U hu hd hδ
  have hh := Triangle.affine_enclosure_on F.triangle k (univ : Set Unit)
    (fun _ => e) hT (by linarith : 0 < 1+δ) (by positivity : 0 ≤ (1-δ)⁻¹)
    (fun _ _ => h) (fun _ _ => hi) (mem_univ ())
  rw [he, inv_pow, mul_comm _ u, ← div_eq_mul_inv] at hh
  exact hh

end Frame

namespace RatTriangle
variable (T : RatTriangle)

/-- The vertices are labelled. A common displacement bound uses Euclidean distance. -/
def Near (r : ℚ) (U : Triangle) : Prop :=
  ∀ i, ‖U.points i - T.frame.vertex i‖ ≤ (r : ℝ)

def Distortion (r : ℚ) (g : Fin 3 → ℚ) (δ : ℚ) : Prop :=
  0 ≤ r ∧ (∀ i, 0 ≤ g i ∧ T.energy i i ≤ g i ^ 2) ∧
    (g 0 + g 1 + g 2) * r ≤ δ ∧ δ < 1

instance (r : ℚ) (g : Fin 3 → ℚ) (δ : ℚ) : Decidable (T.Distortion r g δ) := by
  unfold Distortion
  infer_instance

def expand (δ : ℚ) (I : Box) : Box :=
  ⟨I.lo / (1 + δ)^2, I.hi / (1 - δ)^2⟩

theorem enclose_near {r δ : ℚ} {g : Fin 3 → ℚ} {U : Triangle}
    (h : T.Distortion r g δ) (hu : T.Near r U) (k : SpectralIndex)
    {I : Box} (ht : I.Holds (T.frame.triangle.eigenvalue k)) :
    (expand δ I).Holds (U.eigenvalue k) := by
  have hg (i) : ‖T.frame.normal i‖ ≤ (g i : ℝ) := by
    apply le_of_sq_le_sq _ (by exact_mod_cast (h.2.1 i).1)
    rw [← real_inner_self_eq_norm_sq, T.inner_eq]
    exact_mod_cast (h.2.1 i).2
  have hd : ∑ i, ‖T.frame.normal i‖ * (r : ℝ) ≤ (δ : ℝ) := by
    rw [← Finset.sum_mul, Fin.sum_univ_three]
    exact (mul_le_mul_of_nonneg_right (add_le_add (add_le_add (hg 0) (hg 1)) (hg 2))
      (by exact_mod_cast h.1)).trans (by exact_mod_cast h.2.2.1)
  simp only [expand, Box.Holds, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_one]
  exact T.frame.vertex_enclosure U hu hd (by exact_mod_cast h.2.2.2) k ht

/-- Convert a rational difference of endpoints into a lower bound for the true gap. -/
theorem gap_bound {I J : Box} {x y : ℝ} {c : ℚ}
    (hx : I.Holds x) (hy : J.Holds y) (h : c ≤ J.lo - I.hi) : (c : ℝ) ≤ y - x :=
  le_trans (by exact_mod_cast h : (c : ℝ) ≤ (J.lo : ℝ) - I.hi) (sub_le_sub hy.1 hx.2)

end RatTriangle
end ShapeAnalysis.FEM
