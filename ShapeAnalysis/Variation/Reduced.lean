import ShapeAnalysis.Variation.Motion
import ShapeAnalysis.Variation.Second

/-! Quantitative invertibility at a simple level via reflection of all lower modes. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

namespace Motion
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {u : zeroGraph Ω}

def massForm (Ω : EuclideanDomain d) : Form (zeroGraph Ω) :=
  @squareForm (zeroGraph Ω) (EuclideanL2 Ω) _ _ _ _ (valueZero Ω)
def energyForm (Ω : EuclideanDomain d) : Form (zeroGraph Ω) :=
  @squareForm (zeroGraph Ω) (EuclideanGradL2 Ω) _ _ _ _ (gradZero Ω)

theorem mass_symm (x y : zeroGraph Ω) : massForm Ω x y = massForm Ω y x :=
  real_inner_comm (valueZero Ω y) (valueZero Ω x)
theorem energy_symm (x y : zeroGraph Ω) : energyForm Ω x y = energyForm Ω y x :=
  real_inner_comm (gradZero Ω y) (gradZero Ω x)
theorem mass_sq (x : zeroGraph Ω) : massForm Ω x x = ‖valueZero Ω x‖^2 :=
  real_inner_self_eq_norm_sq (valueZero Ω x)
theorem energy_sq (x : zeroGraph Ω) : energyForm Ω x x = ‖gradZero Ω x‖^2 :=
  real_inner_self_eq_norm_sq (gradZero Ω x)

def penalty (u : zeroGraph Ω) (l : ℝ) : Form (zeroGraph Ω) :=
  (2*l) • (massForm Ω u).smulRight (massForm Ω u)

def reduced (u : zeroGraph Ω) (l : ℝ) : Form (zeroGraph Ω) :=
  energyForm Ω - l • massForm Ω + penalty u l

def stability (l κ : ℝ) := κ * min 1 l

theorem stability_pos {l : ℝ} (hl : 0 < l) (hk : 0 < κ) : 0 < stability l κ :=
  mul_pos hk (lt_min one_pos hl)

theorem reduced_apply (u x y : zeroGraph Ω) (l : ℝ) :
    reduced u l x y = energyForm Ω x y - l * massForm Ω x y +
      2*l*(massForm Ω u x * massForm Ω u y) := rfl

theorem reduced_symm (u x y : zeroGraph Ω) (l : ℝ) :
    reduced u l x y = reduced u l y x := by
  rw [reduced_apply,reduced_apply,energy_symm x,mass_symm x,mul_comm (massForm Ω u x)]

private theorem stable_norm {l : ℝ} (hk : 0 < κ) (x : zeroGraph Ω) :
    stability l κ * ‖x‖^2 ≤ κ*(‖gradZero Ω x‖^2 + l*‖valueZero Ω x‖^2) := by
  rw [stability,Pullback.norm_sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  linarith only [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) l) (sq_nonneg ‖gradZero Ω x‖),
    mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) l) (sq_nonneg ‖valueZero Ω x‖)]

variable (iso : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u)
  (gap : RelativeGap (level Ω k) a b κ)
include iso hu gap

private theorem stable_low {w : zeroGraph Ω}
    (hw : w ∈ (compactProblem Ω).spectralBand (Iic a)) :
    stability (level Ω k) κ * ‖w‖^2 ≤ -reduced u (level Ω k) w w := by
  have ho : massForm Ω u w = 0 :=
    (Submodule.mem_orthogonal' _ _).mp
      ((eigenspace_le_window Ω k ⟨iso.left,iso.right.le⟩ ⟨u,hu.equation,rfl⟩).2) _ ⟨w,hw,rfl⟩
  have hs : ‖gradZero Ω w‖^2 ≤ a*‖valueZero Ω w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (compactProblem Ω).band_bound (s := Iic a) (fun _ t => t) hw
  rw [reduced_apply,ho,mass_sq,energy_sq]
  have hk := gap.pos
  linarith only [stable_norm (l := level Ω k) hk w,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+κ by positivity),
    mul_le_mul_of_nonneg_right gap.low (sq_nonneg ‖valueZero Ω w‖)]

private theorem stable_high {z : zeroGraph Ω}
    (hz : valueZero Ω z ∈ ((compactProblem Ω).massBand a)ᗮ) :
    stability (level Ω k) κ * ‖z‖^2 ≤ reduced u (level Ω k) z z := by
  refine (stable_norm gap.pos z).trans ?_
  obtain ⟨c,w,rfl,ho,hw⟩ := iso.high_split hu hz
  have he : inner ℝ (gradZero Ω u) (gradZero Ω w) = 0 := by
    rw [hu.equation,ho,mul_zero]
  have hm : massForm Ω u (c • u + w) = c := by
    change inner ℝ (valueZero Ω u) (valueZero Ω (c • u + w)) = c
    rw [map_add,map_smul,inner_add_right,real_inner_smul_right,ho,
      real_inner_self_eq_norm_sq,hu.unit]; ring
  rw [reduced_apply,hm,mass_sq,energy_sq]
  simp only [map_add,map_smul,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,ho,he,hu.unit,hu.energy]
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr gap.small),
    mul_le_mul_of_nonneg_right gap.high (sq_nonneg ‖valueZero Ω w‖),
    mul_le_mul_of_nonneg_right gap.small (mul_nonneg (level_pos Ω k).le (sq_nonneg c))]

/-- A gap-dependent bound for the reduced resolvent, in the full graph norm. -/
theorem reduced_bound (x : zeroGraph Ω) :
    stability (level Ω k) κ * ‖x‖ ≤ ‖reduced u (level Ω k) x‖ := by
  by_cases h : x = 0
  · simpa only [h,norm_zero,mul_zero] using (norm_nonneg (reduced u (level Ω k) 0))
  obtain ⟨w,hw,ho⟩ := Cluster.split (compactProblem Ω) a x
  let z := x-w
  have hm : inner ℝ (valueZero Ω w) (valueZero Ω z) = 0 :=
    (Submodule.mem_orthogonal _ _).mp ho _ ⟨w,hw,rfl⟩
  have hg : inner ℝ (gradZero Ω w) (gradZero Ω z) = 0 := Cluster.orthogonal _ hw ho
  have hx : z + w = x := sub_add_cancel _ _
  have hz : valueZero Ω z ∈ ((compactProblem Ω).massBand a)ᗮ := ho
  clear_value z
  have hs : ‖x‖^2 = ‖z‖^2 + ‖w‖^2 := by
    conv_lhs => rw [← hx,add_comm]
    rw [Pullback.norm_sq,Pullback.norm_sq,Pullback.norm_sq,map_add,map_add,
      norm_add_sq_real,norm_add_sq_real,hm,hg]; ring
  have hn : ‖z-w‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine Eq.trans ?_ hs.symm
    rw [norm_sub_rev z w,Pullback.norm_sq,Pullback.norm_sq,Pullback.norm_sq,
      map_sub,map_sub,norm_sub_sq_real,norm_sub_sq_real,hm,hg]; ring
  have hb := (le_abs_self _).trans (show |reduced u (level Ω k) x (z-w)| ≤ ‖reduced u (level Ω k) x‖ * ‖z-w‖ by
    rw [← Real.norm_eq_abs]; exact (reduced u (level Ω k) x).le_opNorm (z-w))
  rw [hn] at hb
  have hid : reduced u (level Ω k) x (z-w) =
      reduced u (level Ω k) z z - reduced u (level Ω k) w w := by
    rw [← hx,map_add,add_apply,map_sub,map_sub,reduced_symm u w z]; ring
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  have hh : stability (level Ω k) κ * ‖x‖^2 =
      stability (level Ω k) κ * (‖z‖^2+‖w‖^2) := by rw [hs]
  rw [mul_assoc,← sq,hh,mul_add]
  refine le_trans ?_ hb
  rw [hid,sub_eq_add_neg]
  exact add_le_add (stable_high iso hu gap hz) (stable_low iso hu gap hw)

end Motion
end ShapeAnalysis.SpecGeo
