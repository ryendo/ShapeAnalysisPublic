import ShapeAnalysis.Schrodinger.Water
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! The angle is measured at O from the two actual displacement vectors. -/

noncomputable section
open Set Real InnerProductGeometry
namespace ShapeAnalysis.Schrodinger.Water

def bondAngle (x : Space) : ℝ :=
  let p := (system x).pos
  InnerProductGeometry.angle (p 1 - p 0) (p 2 - p 0) * 180 / π

theorem bondAngle_eq {x : Space} (hx : x ∈ shapes) : bondAngle x = x 2 := by
  obtain ⟨hu,hv,⟨hl,hr⟩,_⟩ := hx
  let t := x 2 * π / 180
  let a : Space := !₂[1,0,0]
  let b : Space := !₂[cos t,sin t,0]
  have ha : ‖a‖ = 1 := by
    have hs : ‖a‖^2 = 1 := by simp [a,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    nlinarith [norm_nonneg a]
  have hb : ‖b‖ = 1 := by
    have hs : ‖b‖^2 = 1 := by
      simp [b,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    nlinarith [norm_nonneg b]
  have hi : inner ℝ a b = cos t := by
    simp [a,b,PiLp.inner_apply,Fin.sum_univ_succ]
  have h1 : (system x).pos 1 - (system x).pos 0 = x 0 • a := by
    ext i
    fin_cases i <;> simp [system,a]
  have h2 : (system x).pos 2 - (system x).pos 0 = x 1 • b := by
    ext i
    fin_cases i <;> simp [system,b,t]
  have h0 : 0 ≤ t := by unfold t; positivity
  have hπ : t ≤ π := by unfold t; nlinarith [pi_pos]
  unfold bondAngle
  dsimp only
  rw [h1,h2,angle_smul_left_of_pos _ _ hu,angle_smul_right_of_pos _ _ hv,
    InnerProductGeometry.angle,hi,ha,hb,one_mul,div_one,arccos_cos h0 hπ]
  unfold t
  field_simp

end ShapeAnalysis.Schrodinger.Water
