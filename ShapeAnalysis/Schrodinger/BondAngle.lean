import ShapeAnalysis.Schrodinger.NuclearAngle
import ShapeAnalysis.Schrodinger.Spectroscopy

/-! Application to the rigid rotor with equal OH lengths. -/
noncomputable section
open Set Real
namespace ShapeAnalysis.Schrodinger.Water
namespace Spectroscopy

/-- The supplied conversion factor is the length of a bohr in angstroms.
Use the actual OH length in the two equations for the equal-length geometry. -/
def Rotor (u : ℝ) (x : Space) : Prop :=
  x ∈ shapes ∧ x 0 = x 1 ∧
    Aeq * momentA mH mO (u * x 0 * cos (radians (bondAngle x) / 2)) = K ∧
    Beq * momentB mH (u * x 0 * sin (radians (bondAngle x) / 2)) = K

/-- Both existence and the range of every solution, expressed as
the angle at the oxygen. The choice of length unit cancels. -/
theorem reconstructed_bond {u : ℝ} (hu : 0 < u) :
    (∃ x, Rotor u x) ∧
    ∀ x, Rotor u x → bondAngle x ∈ Ioo 104.4828 104.4829 := by
  obtain ⟨t,⟨hl,hh⟩,⟨ht,r,hr,hA,hB⟩,he⟩ := measured_solution
  constructor
  · let x : Space := !₂[r/u,r/u,t]
    have hp := div_pos hr hu
    have hx : x ∈ shapes := ⟨hp,hp,ht,fun h => by
      change t = 0 at h
      linarith⟩
    refine ⟨x,hx,rfl,?_⟩
    rw [bondAngle_eq hx,show u*x 0 = r from mul_div_cancel₀ _ hu.ne']
    exact ⟨hA,hB⟩
  · rintro x ⟨hx,_,hA',hB'⟩
    have hf : Fits mH mO Aeq Beq (bondAngle x) :=
      ⟨by rw [bondAngle_eq hx]; exact hx.2.2.1,_,mul_pos hu hx.1,hA',hB'⟩
    rw [he _ hf]
    exact ⟨hl,hh⟩

end Spectroscopy
end ShapeAnalysis.Schrodinger.Water
