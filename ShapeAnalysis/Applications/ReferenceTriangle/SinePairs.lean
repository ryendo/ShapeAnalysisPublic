import ShapeAnalysis.Numerics.FEM.ReferenceMode

/-! Antisymmetric sine modes on the chamber 0 < u < v < π. -/
noncomputable section
open Set Real MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Sine

def u := t 0
def v (x : Plane) := π - t 1 x
def wave (m : ℕ) (r : ℝ) := sin (m * r)
def pair (m n : ℕ) (x : Plane) :=
  wave m (u x) * wave n (v x) - wave n (u x) * wave m (v x)

theorem smooth_u : ContDiff ℝ ∞ u := contDiff_const.mul (contDiff_const.add px.contDiff)
theorem smooth_v : ContDiff ℝ ∞ v :=
  contDiff_const.sub (contDiff_const.mul (contDiff_const.add py.contDiff))

theorem smooth_pair (m n : ℕ) : ContDiff ℝ ∞ (pair m n) := by
  have U (j : ℕ) : ContDiff ℝ ∞ (fun x => wave j (u x)) :=
    contDiff_sin.comp (contDiff_const.mul smooth_u)
  have V (j : ℕ) : ContDiff ℝ ∞ (fun x => wave j (v x)) :=
    contDiff_sin.comp (contDiff_const.mul smooth_v)
  exact ((U m).mul (V n)).sub ((U n).mul (V m))

theorem chamber {x} (hx : x ∈ closure (domain.carrier : Set Plane)) :
    0 ≤ u x ∧ u x ≤ v x ∧ v x ≤ π := by
  obtain ⟨ha,hb,hc⟩ := Quartic.closure_sides hx
  change 0 ≤ side 0 x at ha
  change 0 ≤ side 1 x at hb
  change 0 ≤ 3 - side 0 x - side 1 x at hc
  unfold u v t k
  refine ⟨by positivity, ?_, sub_le_self _ (by positivity)⟩
  linarith only [mul_nonneg pi_pos.le hc]

theorem wave_step (m : ℕ) (r : ℝ) :
    wave (m+2) r = 2 * cos r * wave (m+1) r - wave m r := by
  unfold wave
  rw [show ((↑(m+2:ℕ):ℝ) * r) = (↑(m+1:ℕ):ℝ) * r + r by push_cast; ring,
    show (m:ℝ) * r = (↑(m+1:ℕ):ℝ) * r - r by push_cast; ring, sin_add, sin_sub]
  ring

/-- Simultaneous division of sin(mθ) by sin θ and of the difference of the
two quotients by cos u − cos v. The identities also hold on the walls. -/
private theorem divide_wave (m : ℕ) :
    ∃ a b d : Plane → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ d ∧
      ∀ x, wave m (u x) = sin (u x) * a x ∧ wave m (v x) = sin (v x) * b x ∧
        a x - b x = (cos (u x) - cos (v x)) * d x := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0,0,0,contDiff_const,contDiff_const,contDiff_const,by simp [wave]⟩
  | one => exact ⟨1,1,0,contDiff_const,contDiff_const,contDiff_const,by simp [wave]⟩
  | more m h₀ h₁ =>
    obtain ⟨a,b,d,ha,hb,hd,h⟩ := h₀
    obtain ⟨A,B,D,hA,hB,hD,H⟩ := h₁
    refine ⟨fun x => 2*cos (u x)*A x-a x, fun x => 2*cos (v x)*B x-b x,
      fun x => 2*(cos (u x)*D x+B x)-d x,
      ((contDiff_const.mul (contDiff_cos.comp smooth_u)).mul hA).sub ha,
      ((contDiff_const.mul (contDiff_cos.comp smooth_v)).mul hB).sub hb,
      (contDiff_const.mul (((contDiff_cos.comp smooth_u).mul hD).add hB)).sub hd, ?_⟩
    intro x
    obtain ⟨e,f,g⟩ := h x
    obtain ⟨E,F,G⟩ := H x
    rw [wave_step, wave_step m (v x), e, f, E, F]
    refine ⟨by ring,by ring,?_⟩
    linear_combination 2 * cos (u x) * G - g

theorem ground_factor (x) : p x = sin (u x) * sin (v x) * (cos (u x) - cos (v x)) := by
  simp [p,s,c,u,v,sin_pi_sub,cos_pi_sub]

theorem pair_factor (m n : ℕ) : ∃ q : Plane → ℝ, ContDiff ℝ ∞ q ∧ pair m n = p * q := by
  obtain ⟨a,b,d,_,hb,hd,h⟩ := divide_wave m
  obtain ⟨A,B,D,_,hB,hD,H⟩ := divide_wave n
  refine ⟨fun x => d x * B x - D x * b x,(hd.mul hB).sub (hD.mul hb),?_⟩
  funext x
  obtain ⟨e,f,g⟩ := h x
  obtain ⟨E,F,G⟩ := H x
  rw [pair,e,f,E,F,Pi.mul_apply,ground_factor]
  linear_combination sin (u x) * sin (v x) * (B x * g - b x * G)

theorem pair_ground : pair 2 1 = (2:ℝ) • p := by
  funext x
  simp [pair,wave,ground_factor,sin_two_mul]
  ring

end ShapeAnalysis.FEM.Reference.Sine
