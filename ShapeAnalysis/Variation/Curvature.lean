import ShapeAnalysis.Variation.PathForms

/-! Second shape derivatives of simple numbered Dirichlet eigenvalues. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

namespace Motion
variable (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex)
  {s t : ℝ}
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {Ω k} {u : zeroGraph Ω}

/-- The first corrector in overlap normalization. -/
def Corrector (k : SpectralIndex) (u w : zeroGraph Ω) : Prop :=
  massForm Ω u w = 0 ∧ reduced u (level Ω k) w =
    -((linearTerm Ω A - linearTerm Ω A u u • massForm Ω) u)

def curvature (u w : zeroGraph Ω) :=
  2*(quadratic Ω A u u + linearTerm Ω A w u)

theorem regularized_zero (u : zeroGraph Ω) :
    Pencil.regularized (energyForm Ω) (linearTerm Ω A) (quadratic Ω A) (massForm Ω)
      (eigen Ω A k) u 0 = reduced u (level Ω k) := by
  ext x y
  simp [Pencil.regularized,Pencil.energy,reduced,penalty]

/-- Construct a differentiable eigenvector and its tangent. No branch data are inputs. -/
theorem second_branch (iso : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u) :
    ∃ (z : ℝ → zeroGraph Ω) (w : zeroGraph Ω), z 0 = u ∧ HasDerivAt z w 0 ∧
      (∀ᶠ t in 𝓝 0, massForm Ω u (z t) = 1 ∧ ∀ y,
        movingForm Ω A t (z t) y = eigen Ω A k t * massForm Ω (z t) y) ∧
      Corrector A k u w ∧ HasDerivAt (eigen Ω A k) (linearTerm Ω A u u) 0 ∧
      HasDerivAt (deriv (eigen Ω A k)) (curvature A u w) 0 := by
  obtain ⟨c,hc⟩ := iso.relative
  have h₀ : massForm Ω u u = 1 := by rw [mass_sq,hu.unit,one_pow]
  have he (v) : energyForm Ω u v = eigen Ω A k 0 * massForm Ω u v := by
    rw [eigen_zero]
    exact hu.equation v
  have hs := small A
  obtain ⟨z,w,hz,hd,heq,ho,hw,h₁,h₂⟩ :=
    Pencil.second (stability_pos (level_pos Ω k) hc.pos)
      (Q := energyForm Ω) (B := linearTerm Ω A) (C := quadratic Ω A)
      (M := massForm Ω) (μ := eigen Ω A k) (u := u)
      (by rw [regularized_zero]; exact reduced_bound iso hu hc)
      h₀ he (moving_symm Ω A) mass_symm (linearTerm_symm Ω A)
      (hs.mono fun _ ht => realized Ω A k (by linarith))
      (hs.mono fun _ ht => continuous Ω A k ht)
  rw [regularized_zero] at hw
  exact ⟨z,w,hz,hd,heq,⟨ho,hw⟩,h₁,h₂⟩

/-- The only spectral hypothesis is simplicity at the reference domain. -/
theorem second (iso : IsolatedLevel Ω k a b) :
    ∃ u w : zeroGraph Ω, UnitMode Ω k u ∧ Corrector A k u w ∧
      HasDerivAt (eigen Ω A k) (linearTerm Ω A u u) 0 ∧
      HasDerivAt (deriv (eigen Ω A k)) (curvature A u w) 0 := by
  obtain ⟨v,hv⟩ := unitMode_exists Ω k
  obtain ⟨_,w,_,_,_,hw,h₁,h₂⟩ := second_branch A iso hv
  exact ⟨v,w,hv,hw,h₁,h₂⟩

end Motion
end ShapeAnalysis.SpecGeo
