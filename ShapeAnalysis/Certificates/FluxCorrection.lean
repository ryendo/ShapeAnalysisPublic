import ShapeAnalysis.Certificates.GridCertificate

/-! Improve a balanced flux by removing a finite space of solenoidal fields. -/
noncomputable section
open SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.Verified.Conforming.Reconstruction
variable {d n m j : ℕ} {Ω : EuclideanDomain d} {P : Pencil n} {V : Conforming Ω P}
  {H : ℝ} (R : V.Reconstruction m H) (Z : (Fin j → ℝ) →ₗ[ℝ] EuclideanGradL2 Ω)

def Solenoidal (Z : (Fin j → ℝ) →ₗ[ℝ] EuclideanGradL2 Ω) :=
  ∀ z w, inner ℝ (Z z) (gradZero Ω w) = 0

/-- Minimizing over a finite correction space preserves all weak load identities.
No independence of its generating columns is required. -/
def improve (hz : Solenoidal Z) : V.Reconstruction m H where
  load := R.load
  trial := R.trial
  data := R.data
  flux := R.flux - Z.range.starProjection.toLinearMap.comp R.defectMap
  balance x w := by
    have h : Z.range.starProjection (R.defect x) ∈ Z.range := by
      rw [Submodule.starProjection_apply]
      exact (Z.range.orthogonalProjectionOnto _).property
    obtain ⟨z,he⟩ := h
    change inner ℝ (R.flux x - Z.range.starProjection (R.defect x)) (gradZero Ω w) = _
    rw [← he,inner_sub_left,hz,sub_zero,R.balance]

theorem least (hz : Solenoidal Z) (x z) :
    ‖(R.improve Z hz).defect x‖ ≤ ‖R.defect x - Z z‖ := by
  have he : (R.improve Z hz).defect x =
      R.defect x - Z.range.starProjection (R.defect x) := by
    change R.flux x - Z.range.starProjection (R.defect x) - gradZero Ω (V.embed (R.trial x)) =
      R.flux x - gradZero Ω (V.embed (R.trial x)) - Z.range.starProjection (R.defect x)
    abel
  rw [he,Z.range.starProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩ (⟨Z z,z,rfl⟩ : Z.range)

theorem no_worse (hz : Solenoidal Z) (x) :
    ‖(R.improve Z hz).defect x‖^2 ≤ ‖R.defect x‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa using R.least Z hz x 0

end ShapeAnalysis.Verified.Conforming.Reconstruction

namespace ShapeAnalysis.FEM
open Verified.Conforming.Reconstruction

/-- Two sweep directions on the same partition give explicit corrections. -/
theorem Sweep.difference {Ω : EuclideanDomain 2} {m : ℕ}
    (s t : Sweep Ω) (S : Cells Ω m) : Solenoidal (s.flux S - t.flux S) := by
  intro z w
  rw [LinearMap.sub_apply,inner_sub_left,s.flux_balance,t.flux_balance,sub_self]

namespace Reference

def vertical : Sweep domain where
  v := axis 1
  length := 3
  nonneg := by norm_num
  exits x hx hy := by
    obtain ⟨ha,_,hc⟩ := (coords x).mp hx
    have h := ((coords _).mp hy).2.1
    simp [axis] at h
    linarith

def corrected {n : ℕ} {P : Verified.Pencil n} (V : Verified.Conforming domain P) (d : ℕ) :=
  (gridReconstruction V d).improve _ (horizontal.difference vertical (frame.grid d))

theorem corrected_enclosure {n : ℕ} {P : Verified.Pencil n} (V : Verified.Conforming domain P)
    (d : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hg : (K • (frame.grid d).mass - (corrected V d).gram).PosSemidef)
    (i : Fin n) (b : Intval2Lean.Box) (hl : 0 ≤ (b.lo:ℝ))
    (hlo : Intval2Lean.Indexed.negIndex (P.A - (b.lo:ℝ) • P.B) ≤ i.val)
    (hup : Intval2Lean.Indexed.negIndex ((b.hi:ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    Triangle.eigenvalue frame.triangle (Verified.ordinal i) ∈
      Set.Icc ((b.lo:ℝ) / (1 + (b.lo:ℝ)*(18/4^d+K))) (b.hi:ℝ) := by
  let R := corrected V d
  have h := R.enclosure (sq_nonneg _) hK
    (R.of_psd _ _ (frame.grid d).load_mass R.gram_eq hg) i b hl hlo hup
  have he : (Real.sqrt 18 / 2^d)^2 = (18:ℝ)/4^d := by
    rw [div_pow,Real.sq_sqrt (by norm_num),← pow_mul,mul_comm d,pow_mul]; norm_num
  rw [he] at h
  exact h

end Reference
end ShapeAnalysis.FEM
