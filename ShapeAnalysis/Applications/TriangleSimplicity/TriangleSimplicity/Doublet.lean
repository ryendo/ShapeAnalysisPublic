import TriangleSimplicity.First
import TriangleSimplicity.Collapse

/-! A finite perturbation estimate about the equilateral triangle.
The comparison uses only a reference spectrum and an energy contraction. -/
noncomputable section
namespace TriangleSimplicity.Doublet
open Real ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry Collapse

def ground := 16*π^2/3
def level := 112*π^2/9
def splitRate : ℝ := 6561/200

theorem levels : 0 < ground ∧ ground ≤ 53 ∧ 122 ≤ level ∧ level ≤ 123 ∧
    210 ≤ 64*π^2/3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2
  have k := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  unfold ground level
  constructor
  · positivity
  all_goals repeat' first | constructor | linarith

abbrev Three := (ℝ × ℝ) × ℝ
def m0 (z : Three) := z.1.1^2 + z.1.2^2 + z.2^2
def a0 (z : Three) := ground*z.1.1^2 + level*(z.1.2^2+z.2^2)

/-- Data for the reference form expressed on the physical space via an
L²-isometry. The last two basis vectors diagonalize the trace-free part.
Only the reference form has prescribed eigenvalues. -/
structure Frame (T : Triangle) (m η : ℝ) where
  A : V T → ℝ
  B : V T → ℝ
  form (u) : energy u = m*(A u + η*B u)
  bounded (u) : |B u| ≤ A u
  lift : Three →ₗ[ℝ] V T
  coeff : V T →ₗ[ℝ] Three
  readback (z) : coeff (lift z) = z
  mass_lift (z) : mass (lift z) = m0 z
  energy_lift (z) : A (lift z) = a0 z
  modes (b c : ℝ) : B (lift ((0,b),c)) = splitRate*(c^2-b^2)
  orth (u) (h : coeff u = 0) : 210 * mass u ≤ A u
  decomp (z u) (h : coeff u = 0) :
    mass (lift z + u) = m0 z + mass u ∧ A (lift z + u) = a0 z + A u

variable {T : Triangle} {m η : ℝ}

theorem mass_pos {u : V T} (hu : u ≠ 0) : 0 < mass u :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (SpecGeo.Pullback.value_injective _)).mpr hu))

theorem quot_le {u : V T} (hu : u ≠ 0) {v : ℝ} (h : energy u ≤ v*mass u) :
    variationalRayleighQuotient (SpecGeo.problem (domain T)) u ≤ v := by
  rw [SpecGeo.Pullback.quotient]
  exact (div_le_iff₀ (mass_pos hu)).mpr h

theorem lower_kernel {k : SpectralIndex} {W : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (f : V T →ₗ[ℝ] W) (hk : Module.finrank ℝ W < k.val)
    {v : ℝ} (h : ∀ u, f u = 0 → v*mass u ≤ energy u) :
    v ≤ eigenvalue T k := by
  refine SpecGeo.lower_of_trials (domain T) ?_
  intro L
  let g := f.comp L.carrier.subtype
  have hn : ¬ Function.Injective g := by
    intro hi
    have he := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin] at he
    exact (not_le.mpr hk) he
  obtain ⟨u,w,hw,hne⟩ := Function.not_injective_iff.mp hn
  let z := u-w
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hp : (z:V T) ≠ 0 := fun h' => hz (Subtype.ext h')
  refine ⟨z,hz,?_⟩
  rw [SpecGeo.Pullback.quotient]
  exact (le_div_iff₀ (mass_pos hp)).mpr (h z (by change g (u-w) = 0; rw [map_sub,hw,sub_self]))

/-- A bound on the value at 1 of a quadratic satisfying a two-sided
constraint on the whole real line. On the lower side use the negative
of the perturbation. -/
def Control (α β : ℝ) : Prop := ∀ b r z c : ℝ,
  (∀ t : ℝ, |(t^2-t)*(-splitRate*b^2) + t*z + (1-t)*c| ≤ t^2*(level*b^2)+r) →
    z ≤ α*b^2 + β*r

theorem tight : Control (-20) 10 := by
  intro b r z c h
  have h₁ := (abs_le.mp (h (1/10))).2
  have h₂ := (abs_le.mp (h (-1/10))).1
  unfold splitRate at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right levels.2.2.2.1 (sq_nonneg b),sq_nonneg b]

theorem ground_control : Control (-17) 7.8 := by
  intro b r z c h
  have h₁ := (abs_le.mp (h (1/10))).2
  have h₂ := (abs_le.mp (h (-14/85))).1
  unfold splitRate at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right levels.2.2.2.1 (sq_nonneg b),sq_nonneg b]

theorem high_control : Control 15 2.68 := by
  intro b r z c h
  have h₁ := (abs_le.mp (h (3/10))).2
  have h₂ := (abs_le.mp (h (-8/15))).1
  unfold splitRate at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right levels.2.2.2.1 (sq_nonneg b),sq_nonneg b]

namespace Frame
variable (F : Frame T m η)

private theorem quadratic (v w : V T) (t : ℝ) :
    energy (t • v+w) = (t^2-t)*energy v + t*energy (v+w) + (1-t)*energy w := by
  simp only [energy,map_add,map_smul,norm_add_sq_real,real_inner_smul_left,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem interpolate (hm : 0 < m) (hp : 0 < η) (v w : V T)
    (he : ∀ t : ℝ, F.A (t • v+w) = t^2*F.A v + F.A w) (t : ℝ) :
    |(t^2-t)*F.B v + t*F.B (v+w) + (1-t)*F.B w| ≤ t^2*F.A v + F.A w := by
  have eq := quadratic v w t
  rw [F.form,F.form,F.form,F.form,he,show F.A (v+w) = F.A v + F.A w by
    simpa using he 1] at eq
  have h : F.B (t • v+w) = (t^2-t)*F.B v + t*F.B (v+w) + (1-t)*F.B w := by
    apply mul_left_cancel₀ (mul_pos hm hp).ne'
    linear_combination eq
  rw [← h,← he]
  exact F.bounded _

theorem upper_energy (b a : ℝ) (hm : 0 < m) (hp : 0 < η)
    {α β : ℝ} (hc : Control α β) (hk : (1+β*η)*ground ≤ level+α*η) :
    energy (F.lift ((a,b),0)) ≤ m * (level+α*η) * mass (F.lift ((a,b),0)) := by
  let v := F.lift ((0,b),0)
  let w := F.lift ((a,0),0)
  have he : v+w = F.lift ((a,b),0) := by simp [v,w,← map_add,Prod.mk_add_mk]
  have hv : F.A v = level*b^2 := by simp [v,F.energy_lift,a0]
  have hw : F.A w = ground*a^2 := by simp [w,F.energy_lift,a0]
  have hs (t : ℝ) : F.A (t • v+w) = t^2*F.A v + F.A w := by
    rw [hv,hw]
    simp [v,w,← map_smul,← map_add,Prod.mk_add_mk,Prod.smul_mk,F.energy_lift,a0]
    ring
  have hB : F.B (F.lift ((a,b),0)) ≤ α*b^2 + β*(ground*a^2) := by
    apply hc b _ _ (F.B w)
    intro t
    have h := F.interpolate hm hp v w hs t
    rw [he,hv,hw,show F.B v = -splitRate*b^2 by simp [v,F.modes]] at h
    exact h
  rw [F.form,F.mass_lift,F.energy_lift,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  unfold a0 m0
  linarith only [mul_le_mul_of_nonneg_left hB hp.le,mul_le_mul_of_nonneg_right hk (sq_nonneg a)]

theorem lower_energy (u : V T) (hu : (F.coeff u).1 = 0)
    (hm : 0 < m) (hp : 0 < η) {γ δ : ℝ} (hc : Control γ δ)
    (hδ : 0 ≤ 1-δ*η) (hk : level-γ*η ≤ (1-δ*η)*210) :
    m * (level-γ*η) * mass u ≤ energy u := by
  let b := (F.coeff u).2
  let v := F.lift ((0,0),b)
  let w := u-v
  have he : v+w = u := add_sub_cancel _ _
  have hw : F.coeff w = 0 := by
    unfold w v
    rw [map_sub,F.readback,sub_eq_zero]
    exact Prod.ext hu rfl
  obtain ⟨hM,hA⟩ := F.decomp ((0,0),b) w hw
  rw [show F.lift ((0,0),b)+w = u from he] at hM hA
  simp only [a0,m0,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hM hA
  have hv : F.A v = level*b^2 := by simp [v,F.energy_lift,a0]
  have hs (t : ℝ) : F.A (t • v+w) = t^2*F.A v + F.A w := by
    rw [hv]
    unfold v
    rw [← map_smul,(F.decomp _ w hw).2]
    simp [a0,Prod.smul_mk]
    ring
  have hB : -F.B u ≤ γ*b^2 + δ*F.A w := by
    apply hc b _ _ (-F.B w)
    intro t
    have h := F.interpolate hm hp v w hs t
    rw [he,hv,show F.B v = splitRate*b^2 by simp [v,F.modes]] at h
    rw [show (t^2-t)*(-splitRate*b^2) + t*(-F.B u) + (1-t)*(-F.B w) =
      -((t^2-t)*(splitRate*b^2) + t*F.B u + (1-t)*F.B w) by ring,abs_neg]
    exact h
  rw [F.form,hM,hA,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  linarith only [mul_le_mul_of_nonneg_left hB hp.le,
    mul_le_mul_of_nonneg_left (F.orth w hw) hδ,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ mass w from sq_nonneg _)]

theorem gap_of_control (hm : 0 < m) (hp : 0 < η) (F : Frame T m η)
    {α β γ δ : ℝ} (h₁ : Control α β) (h₂ : Control γ δ)
    (h₃ : (1+β*η)*ground ≤ level+α*η) (h₄ : 0 ≤ 1-δ*η)
    (h₅ : level-γ*η ≤ (1-δ*η)*210) :
    eigenvalue T 2 + (-α-γ)*m*η ≤ eigenvalue T 3 := by
  let J := F.lift.comp (LinearMap.inl ℝ (ℝ × ℝ) ℝ)
  have hi : Function.Injective J := by
    intro u v h
    change F.lift (u,0) = F.lift (v,0) at h
    apply_fun F.coeff at h
    rw [F.readback,F.readback] at h
    exact congrArg Prod.fst h
  have up : eigenvalue T 2 ≤ m*(level+α*η) := by
    refine SpecGeo.upper_of_injection (domain T) J hi ?_ (fun x hx =>
      quot_le ((map_ne_zero_iff J hi).mpr hx) (F.upper_energy x.2 x.1 hm hp h₁ h₃))
    rw [Module.finrank_prod]; norm_num
  have lo : m*(level-γ*η) ≤ eigenvalue T 3 := by
    refine lower_kernel ((LinearMap.fst ℝ (ℝ × ℝ) ℝ).comp F.coeff) ?_
      (fun u hu => F.lower_energy u hu hm hp h₂ h₄ h₅)
    rw [Module.finrank_prod]; norm_num
  linarith only [up,lo]

theorem gap (hm : 0 < m) (hp : 0 < η) (hs : η ≤ 0.03) (F : Frame T m η) :
    eigenvalue T 2 + 40*m*η ≤ eigenvalue T 3 := by
  rw [show (40:ℝ) = -(-20)-(-20) by norm_num]
  refine F.gap_of_control hm hp tight tight ?_ (by linarith) ?_
  · linarith only [mul_le_mul_of_nonneg_left levels.2.1 (show 0 ≤ 1+10*η by positivity),
      levels.2.2.1,hs]
  linarith only [levels.2.2.2.1,hs]

theorem wide_gap (hm : 0 < m) (hp : 0 < η) (hs : η ≤ 0.158) (F : Frame T m η) :
    eigenvalue T 2 + 2*m*η ≤ eigenvalue T 3 := by
  have h := F.gap_of_control hm hp ground_control high_control (by
    linarith only [mul_le_mul_of_nonneg_left levels.2.1 (show 0 ≤ 1+7.8*η by positivity),
      levels.2.2.1,hs]) (by linarith) (by linarith only [levels.2.2.2.1,hs])
  linarith only [h]

theorem simple (hm : 0 < m) (hp : 0 < η) (hs : η ≤ 0.158) (F : Frame T m η) :
    SimpleSecond T := by
  apply (simple_iff_upper_gap T).mpr
  linarith only [F.wide_gap hm hp hs,show 0 < 2*m*η by positivity]

end Frame
end TriangleSimplicity.Doublet
