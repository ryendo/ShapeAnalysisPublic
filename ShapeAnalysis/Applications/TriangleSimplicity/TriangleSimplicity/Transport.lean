import TriangleSimplicity.Geometry

/-! Explicit affine transport, including oblique triangles. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open SpectralGeometry Real
namespace TriangleSimplicity

def warp (x y : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun u := point ((u 0 - x*(u 0 + u 1))/3) (-y*(u 0 + u 1)/3)
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

theorem warp_injective (x y : ℝ) (hy : 0 < y) : Function.Injective (warp x y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have a : (v 0 - x*(v 0+v 1))/3 = 0 := congrArg (· 0) hv
  have b : -y*(v 0+v 1)/3 = 0 := congrArg (· 1) hv
  have h : v 0 + v 1 = 0 := (mul_eq_zero.mp
    (div_eq_zero_iff.mp b |>.resolve_right (by norm_num))).resolve_left (neg_ne_zero.mpr hy.ne')
  rw [h, mul_zero] at a
  ext i; fin_cases i
  · change v 0 = 0; linarith
  · change v 1 = 0; linarith

def fromRef (x y : ℝ) (hy : 0 < y) : Plane ≃ᴬ[ℝ] Plane :=
  (LinearEquiv.ofInjectiveEndo _ (warp_injective x y hy)).toContinuousLinearEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ Plane (point ((1+x)/3) (y/3)))

def triangle (x y : ℝ) (hy : 0 < y) : Triangle :=
  transform Reference.frame.triangle (fromRef x y hy)

theorem triangle_apex (x y : ℝ) (hy : 0 < y) : AtApex (triangle x y hy) x y := by
  have f (u : Plane) : fromRef x y hy u = point ((1+x)/3) (y/3) + warp x y u := rfl
  constructor
  · change fromRef x y hy (point 2 (-1)) = _
    rw [f]; ext i; fin_cases i <;> simp [warp] <;> ring
  · change fromRef x y hy (point (-1) 2) = _
    rw [f]; ext i; fin_cases i <;> simp [warp] <;> ring
  · change fromRef x y hy (point (-1) (-1)) = _
    rw [f]; ext i; fin_cases i <;> simp [warp] <;> ring

theorem AtApex.eq {T : Triangle} {x y : ℝ} (p : AtApex T x y) (hy : 0 < y) :
    T = triangle x y hy := by
  have q := triangle_apex x y hy
  apply Affine.Simplex.ext
  intro i
  fin_cases i
  · exact p.right.trans q.right.symm
  · exact p.left.trans q.left.symm
  · exact p.apex.trans q.apex.symm

def large (x y : ℝ) := Real.sqrt (((1+2*y)^2 + (2*x-1)^2)/72)
def small (x y : ℝ) := Real.sqrt (((1-2*y)^2 + (2*x-1)^2)/72)

theorem singular (x y : ℝ) (v : Plane) :
    (large x y - small x y) * ‖v‖ ≤ ‖warp x y v‖ ∧
    ‖warp x y v‖ ≤ (large x y + small x y) * ‖v‖ := by
  let a := v 0 - v 1
  let b := v 0 + v 1
  let d := 2*x-1
  let u := point (((1+2*y)*a-d*b)/12) ((-d*a-(1+2*y)*b)/12)
  let w := point (((1-2*y)*a-d*b)/12) ((d*a+(1-2*y)*b)/12)
  have e : warp x y v = u+w := by
    ext i; fin_cases i <;> simp [u,w,a,b,d,warp] <;> ring
  have hu : ‖u‖ = large x y * ‖v‖ := by
    unfold large
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_plane, norm_plane]
    simp only [u,point_zero,point_one,a,b,d]
    ring
  have hw : ‖w‖ = small x y * ‖v‖ := by
    unfold small
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_plane, norm_plane]
    simp only [w,point_zero,point_one,a,b,d]
    ring
  rw [e, sub_mul, add_mul, ← hu, ← hw]
  exact ⟨by have h := norm_sub_le (u+w) w; rw [add_sub_cancel_right] at h; linarith, norm_add_le _ _⟩

theorem reference_bounds {x y : ℝ} (hy : 0 < y) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ v, a * ‖v‖ ≤ ‖warp x y v‖ ∧ ‖warp x y v‖ ≤ b * ‖v‖)
    (i : SpectralIndex) :
    eigenvalue Reference.frame.triangle i / b^2 ≤ eigenvalue (triangle x y hy) i ∧
    eigenvalue (triangle x y hy) i ≤ eigenvalue Reference.frame.triangle i / a^2 := by
  let e := fromRef x y hy
  have hr (v) : ‖e.toAffineEquiv.linear v‖ ≤ b * ‖v‖ := (h v).2
  have hl (v) : ‖e.symm.toAffineEquiv.linear v‖ ≤ a⁻¹ * ‖v‖ := by
    have h' : a * ‖e.toAffineEquiv.linear.symm v‖ ≤
        ‖e.toAffineEquiv.linear (e.toAffineEquiv.linear.symm v)‖ := (h _).1
    rw [LinearEquiv.apply_symm_apply] at h'
    exact (le_inv_mul_iff₀ ha).mpr h'
  have H := affine_enclosure_on Reference.frame.triangle i (Set.univ : Set Unit) (fun _ => e)
    ⟨le_rfl,le_rfl⟩ hb (inv_nonneg.mpr ha.le) (fun _ _ => hr) (fun _ _ => hl)
      (Set.mem_univ ())
  rw [div_eq_inv_mul (eigenvalue _ _) (a^2), ← inv_pow]
  exact H

/-- The entire disc cut out by this inequality is handled without FEM. -/
def RightRegion (x y : ℝ) : Prop :=
  10 * (large x y + small x y)^2 < 13 * (large x y - small x y)^2

theorem right_gaps {x y : ℝ} (hy : 0 < y) (hr : RightRegion x y) :
    Gaps (triangle x y hy) := by
  have hl : small x y < large x y := by
    apply Real.sqrt_lt_sqrt (by positivity)
    linarith
  have hp : 0 ≤ small x y := Real.sqrt_nonneg _
  have ha := sub_pos.mpr hl
  have hb := add_pos_of_pos_of_nonneg (hp.trans_lt hl) hp
  have H := reference_bounds hy ha hb (singular x y)
  unfold RightRegion at hr
  have p := sq_pos_of_pos Real.pi_pos
  constructor
  · refine (H 1).2.trans_lt (lt_of_lt_of_le ?_ (H 2).1)
    rw [Sine.exact_first, Sine.exact_second, div_lt_div_iff₀ (sq_pos_of_pos ha) (sq_pos_of_pos hb)]
    linarith only [mul_lt_mul_of_pos_right hr p, mul_pos (sq_pos_of_pos ha) p]
  · refine (H 2).2.trans_lt (lt_of_lt_of_le ?_ (H 3).1)
    rw [Sine.exact_second, Sine.exact_third, div_lt_div_iff₀ (sq_pos_of_pos ha) (sq_pos_of_pos hb)]
    linarith only [mul_lt_mul_of_pos_right hr p]

theorem simple_right_region {T : Triangle} {x y : ℝ} (p : AtApex T x y)
    (hy : 0 < y) (hr : RightRegion x y) : SimpleSecond T := by
  rw [simple_iff, p.eq hy]
  exact right_gaps hy hr

end TriangleSimplicity
