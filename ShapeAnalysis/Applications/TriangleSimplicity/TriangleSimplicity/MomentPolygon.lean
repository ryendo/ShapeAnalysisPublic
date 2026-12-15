import TriangleSimplicity.MomentMetric
import TriangleSimplicity.Thin

/-! One affine separator on a pentagon in (x,z), with z = x²+y². -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle Set Real
namespace TriangleSimplicity.Moments

def Fits (s : Space) (x z : ℝ) := Vertex s x z (75.75 + 80*(z-1.5*x))

structure Pentagon (s : Space) : Prop where
  sw : Fits s 0.5 0.345
  base : Fits s 0.725 0.615
  se : Fits s 0.95 0.9975
  ne : Fits s 0.95 1.525
  nw : Fits s 0.5 0.85

variable {s : Space} {x z : ℝ}

/-- Restrict the affine pencil and its threshold to any line. -/
private theorem edge (X Z : ℝ → ℝ) (a b t : ℝ)
    (p : Fits s (X a) (Z a)) (q : Fits s (X b) (Z b))
    (h : t ∈ Icc a b)
    (hx : ∀ r, X ((1-r)*a+r*b) = (1-r)*X a+r*X b)
    (hz : ∀ r, Z ((1-r)*a+r*b) = (1-r)*Z a+r*Z b) : Fits s (X t) (Z t) := by
  rcases h.1.eq_or_lt with e|e
  · exact e ▸ p
  have hab := e.trans_le h.2
  let r := (t-a)/(b-a)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hab.le)
  have hl : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [h.2]))
  have he : r*(b-a) = t-a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  rw [show t = (1-r)*a+r*b by linarith only [he],hx,hz]
  constructor
  · intro w
    have h := add_le_add (mul_le_mul_of_nonneg_left (p.1 w) hl)
      (mul_le_mul_of_nonneg_left (q.1 w) hr)
    unfold form at *
    linarith only [h]
  intro w hw
  have h := add_le_add (mul_le_mul_of_nonneg_left (p.2 w hw) hl)
    (mul_le_mul_of_nonneg_left (q.2 w hw) hr)
  unfold form at *
  linarith only [h]

theorem Pentagon.inside (h : Pentagon s) (hx : x ∈ Icc (0.5:ℝ) 0.95)
    (l : 1.2*x-0.255 ≤ z) (r : 1.7*x-0.6175 ≤ z) (u : z ≤ 1.5*x+0.1) :
    Fits s x z := by
  have top : Fits s x (1.5*x+0.1) := by
    refine edge id (fun t => 1.5*t+0.1) 0.5 0.95 x ?_ ?_ hx (by intro; rfl) (by intro; ring)
    · convert h.nw using 1 <;> norm_num
    · convert h.ne using 1 <;> norm_num
  have up {v} (pv : Fits s x v) (hv : v ≤ z) : Fits s x z :=
    edge (fun _ => x) id v _ z pv top ⟨hv,u⟩ (by intro; ring) (by intro; rfl)
  rcases le_total x 0.725 with h₁|h₁
  · apply up _ l
    refine edge id (fun t => 1.2*t-0.255) 0.5 0.725 x ?_ ?_ ⟨hx.1,h₁⟩ (by intro; rfl) (by intro; ring)
    · convert h.sw using 1 <;> norm_num
    · convert h.base using 1 <;> norm_num
  apply up _ r
  refine edge id (fun t => 1.7*t-0.6175) 0.725 0.95 x ?_ ?_ ⟨h₁,hx.2⟩ (by intro; rfl) (by intro; ring)
  · convert h.base using 1 <;> norm_num
  · convert h.se using 1 <;> norm_num

variable {T : Triangle} {y : ℝ}

theorem middle (h : Pentagon s) (p : Chart T x y) (hl : 0.3247 < y)
    (hu : y^2+(x-0.75)^2 ≤ 0.6625) :
    eigenvalue T 2 ≤ 80+(30.7+80*(x-0.75)^2)/y^2 ∧
    80+(30.75+80*(x-0.75)^2)/y^2 ≤ eigenvalue T 3 := by
  have e : 0.105 ≤ y^2 := by nlinarith
  have f := h.inside (x := x) (z := x^2+y^2) ⟨by linarith [p.half],by nlinarith [p.disk]⟩
    (by linarith [sq_nonneg (x-0.6)]) (by linarith [sq_nonneg (x-0.85)]) (by linarith)
  have := p.height
  convert sandwich p f using 2 <;> field_simp <;> ring

theorem cap (p : Chart T x y) (hu : 0.6625 ≤ y^2+(x-0.75)^2) :
    Doublet.strain x y ≤ 1/7 := by
  have hx : x ≤ 0.6 := by linarith [p.disk]
  have h : 16*(Doublet.denom x y)^2 ≤ 49*y^2 := by
    have a := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 53*x-24.1 by linarith [p.half])
    have b := mul_nonneg (show 0 ≤ x^2+y^2-1.5*x-0.1 by linarith)
      (show 0 ≤ 15.4+8*x-16*(x^2+y^2) by linarith [p.disk,p.half])
    unfold Doublet.denom
    linarith only [a,b]
  have hd : 0 < Doublet.denom x y := by unfold Doublet.denom; positivity
  rw [Doublet.strain,div_le_iff₀ hd]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  unfold Doublet.dev Doublet.denom at *
  linarith only [h]

open Collapse Doublet

/-- A single height-dependent bound from the three estimates. -/
theorem height_gap (h : Pentagon s) (p : Chart T x y) :
    0 < 1/4-y^2/3 ∧ 1/4-y^2/3 ≤ (delta y)^2 * (eigenvalue T 3 - eigenvalue T 2) := by
  have hy := p.height
  have hd := delta_pos hy
  have hc := delta_cube hy
  have hv : 0 < 1/4-y^2/3 := by
    rcases p.puncture with hx|hx
    · nlinarith [p.disk,p.half,sq_pos_of_ne_zero (sub_ne_zero.mpr hx)]
    rcases hx.lt_or_gt with e|e <;> nlinarith [p.disk,p.half]
  refine ⟨hv,?_⟩
  rcases le_or_gt y 0.3247 with ht|ht
  · have a := band_margin p ht
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)] at a
    linarith only [a,sq_nonneg y]
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [← mul_assoc,← pow_succ',hc]
  rcases le_total (y^2+(x-0.75)^2) 0.6625 with he|he
  · obtain ⟨a,b⟩ := middle h p ht he
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at a
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)] at b
    linarith only [a,b,congrArg (fun t => t * delta y) hc,
      sq_nonneg ((delta y)^2-1),sq_nonneg (delta y-3/4)]
  have hp := strain_pos p
  obtain ⟨F⟩ := Equi.frame Equi.moments p.toAtApex hy hp
  have hn : 0 < denom x y := by unfold denom; positivity
  have a := F.wide_gap (by unfold Doublet.scale; positivity) hp (by linarith only [cap p he])
  rw [← le_sub_iff_add_le',Doublet.scale,strain] at a
  have b : 3/4-y^2 ≤ √((dev x y)^2+3*(x-1/2)^2) := by
    apply Real.le_sqrt_of_sq_le
    unfold dev
    linarith only [sq_nonneg (x-1/2),sq_nonneg ((x-1/2)^2),sq_nonneg (y*(x-1/2))]
  generalize √((dev x y)^2+3*(x-1/2)^2) = r at a b
  field_simp at a
  have hd' : delta y ≤ 2 := by
    apply (pow_le_pow_iff_left₀ hd.le (by norm_num) (by decide : 3 ≠ 0)).mp
    linarith only [hc,hv]
  linarith only [a,b,hv,mul_le_mul_of_nonneg_right hd' hv.le]

theorem main (h : Pentagon s) : MainStatement := by
  intro T hn
  obtain ⟨U,x,y,p,hg⟩ := normalize_apex T hn
  have a := height_gap h p
  exact (simple_iff T).mpr (hg ⟨First.gap U,sub_pos.mp
    (pos_of_mul_pos_right (a.1.trans_le a.2) (sq_nonneg _))⟩)

end TriangleSimplicity.Moments
