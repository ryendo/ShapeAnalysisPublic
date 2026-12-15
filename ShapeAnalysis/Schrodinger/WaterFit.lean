import ShapeAnalysis.Schrodinger.WaterMinimum
import ShapeAnalysis.Schrodinger.BondAngle

/-! Energy-based reconstruction of the HOH angle. The inputs are ten
rounded energies per stencil. All conclusions about the fitted energy
are exact. Transfer to the variational infimum needs separate estimates. -/

noncomputable section
open Set
namespace ShapeAnalysis.Schrodinger.Water.Fit

/-- The two OH distances in angstroms are r + a(x ± z).
The angle in degrees is t + b y. The ten entries give total energies in
picohartree at the center, the four axis neighbors, the four corners
in (x,y), and (0,0,1). Exchange of H nuclei reverses z. -/
structure Stencil where
  r : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  e : ℝ
  xp : ℝ
  xm : ℝ
  yp : ℝ
  ym : ℝ
  pp : ℝ
  pm : ℝ
  mp : ℝ
  mm : ℝ
  split : ℝ

namespace Stencil
variable (s : Stencil)

def A := (s.xp + s.xm - 2*s.e)/2
def B := (s.yp + s.ym - 2*s.e)/2
def C := (s.pp - s.pm - s.mp + s.mm)/4
def D := (s.xp - s.xm)/2
def E := (s.yp - s.ym)/2
def F := s.split - s.e

/-- Quadratic Taylor model from centered differences. -/
def Q (x y z : ℝ) :=
  s.e + s.A*x^2 + s.B*y^2 + s.C*x*y + s.D*x + s.E*y + s.F*z^2

def θ (y : ℝ) := s.t + s.b*y
def det := 4*s.A*s.B - s.C^2
def X := (s.C*s.E - 2*s.B*s.D)/s.det
def Y := (s.C*s.D - 2*s.A*s.E)/s.det

theorem stationary (h : 0 < s.det) :
    2*s.A*s.X + s.C*s.Y + s.D = 0 ∧ s.C*s.X + 2*s.B*s.Y + s.E = 0 := by
  unfold X Y
  constructor <;> field_simp <;> unfold det <;> ring

/-- Square completion eliminates the mean radius and leaves a sharp
angular energy cost. This holds even for unequal OH distances. -/
theorem squares (h : 0 < s.det) (x y z : ℝ) :
    4*s.A*(s.Q x y z - s.Q s.X s.Y 0) =
      (2*s.A*(x-s.X)+s.C*(y-s.Y))^2 + s.det*(y-s.Y)^2 + 4*s.A*s.F*z^2 := by
  obtain ⟨hx,hy⟩ := s.stationary h
  unfold Q det
  linear_combination 4*s.A*(x-s.X)*hx + 4*s.A*(y-s.Y)*hy

structure Positive : Prop where
  radial : 0 < s.A
  bend : 0 < s.det
  split : 0 < s.F

theorem minimum (h : s.Positive) (x y z : ℝ) :
    s.Q s.X s.Y 0 ≤ s.Q x y z ∧
    (s.Q x y z = s.Q s.X s.Y 0 → x = s.X ∧ y = s.Y ∧ z = 0) := by
  have ha := h.radial
  have hd := h.bend
  have hf := h.split
  have hs := s.squares hd x y z
  have h1 := sq_nonneg (2*s.A*(x-s.X)+s.C*(y-s.Y))
  have h2 := mul_nonneg hd.le (sq_nonneg (y-s.Y))
  have h3 := mul_nonneg (show 0 ≤ 4*s.A*s.F by positivity) (sq_nonneg z)
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*s.A by positivity)
    rw [hs]
    exact add_nonneg (add_nonneg h1 h2) h3
  · intro he
    rw [he,sub_self,mul_zero] at hs
    have hy : y = s.Y := by
      by_contra hy
      linarith only [hs,h1,h3,mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))]
    have hz : z = 0 := by
      by_contra hz
      linarith only [hs,h1,h2,mul_pos (show 0 < 4*s.A*s.F by positivity) (sq_pos_of_ne_zero hz)]
    rw [hy,sub_self,mul_zero,add_zero,hz] at hs
    symm at hs
    simp [ha.ne',sub_eq_zero] at hs
    exact ⟨hs,hy,hz⟩

theorem cost (h : s.Positive) (x y z : ℝ) :
    s.det*(s.θ y - s.θ s.Y)^2 ≤ 4*s.A*s.b^2*(s.Q x y z - s.Q s.X s.Y 0) := by
  have ha := h.radial
  have hf := h.split
  have ht : s.θ y - s.θ s.Y = s.b*(y-s.Y) := by unfold θ; ring
  rw [ht,mul_pow]
  have hi : s.det*(y-s.Y)^2 ≤ 4*s.A*(s.Q x y z - s.Q s.X s.Y 0) := by
    rw [s.squares h.bend]
    linarith only [sq_nonneg (2*s.A*(x-s.X)+s.C*(y-s.Y)),
      mul_nonneg (show 0 ≤ 4*s.A*s.F by positivity) (sq_nonneg z)]
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg s.b)]

/-- A picohartree cost per squared degree. -/
theorem lower (h : s.Positive) (hb : 0 < s.b) {k : ℝ}
    (hk : 4*s.A*s.b^2*k ≤ s.det) (x y z : ℝ) :
    k*(s.θ y - s.θ s.Y)^2 ≤ s.Q x y z - s.Q s.X s.Y 0 := by
  have ha := h.radial
  apply le_of_mul_le_mul_left _ (show 0 < 4*s.A*s.b^2 by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans (s.cost h x y z)

/-- A shift-independent test for an energy sublevel in the fitted model. -/
theorem sublevel (h : s.Positive) (hb : 0 < s.b)
    (hk : 4*s.A*s.b^2*24000000 ≤ s.det)
    (hc : s.θ s.Y ∈ Ioo 104.25 104.75)
    {x y z : ℝ} (he : s.Q x y z - s.Q s.X s.Y 0 ≤ 1500000) :
    s.θ y ∈ Ioo 104 105 := by
  have hi := (s.lower h hb hk x y z).trans he
  have h1 : -(1/4:ℝ) ≤ s.θ y - s.θ s.Y := by
    by_contra! hn
    nlinarith only [hi,hn,sq_nonneg (s.θ y - s.θ s.Y + 1/4)]
  have h2 : s.θ y - s.θ s.Y ≤ 1/4 := by
    by_contra! hn
    nlinarith only [hi,hn,sq_nonneg (s.θ y - s.θ s.Y - 1/4)]
  exact ⟨by linarith [hc.1],by linarith [hc.2]⟩

/-- Evaluate the model on a nuclear geometry. u converts bohr to angstroms. -/
def model (u : ℝ) (w : Space) :=
  s.Q ((u*(w 0+w 1)/2-s.r)/s.a) ((w 2-s.t)/s.b) (u*(w 0-w 1)/(2*s.a))

/-- Lift the unrestricted quadratic problem to the full physical shape
domain. The minimum exists, and every minimizer has the indicated angle
and equal lengths. The lengths are allowed to vary independently. -/
theorem geometry (h : s.Positive) {u : ℝ} (hu : 0 < u)
    (ha : 0 < s.a) (hb : 0 < s.b) (hr : 0 < s.r+s.a*s.X)
    (ht : s.θ s.Y ∈ Ioo 0 180) :
    (∃ w ∈ shapes, IsMinOn (s.model u) shapes w) ∧
    ∀ w ∈ shapes, IsMinOn (s.model u) shapes w →
      w 0 = w 1 ∧ bondAngle w = s.θ s.Y := by
  let r := (s.r+s.a*s.X)/u
  let v : Space := !₂[r,r,s.θ s.Y]
  have hp : 0 < r := div_pos hr hu
  have hv : v ∈ shapes := ⟨hp,hp,⟨ht.1.le,ht.2.le⟩,fun h => ht.1.ne' h |>.elim⟩
  have he : s.model u v = s.Q s.X s.Y 0 := by
    change s.Q ((u*(r+r)/2-s.r)/s.a) ((s.θ s.Y-s.t)/s.b) (u*(r-r)/(2*s.a)) = _
    rw [sub_self,mul_zero,zero_div]
    congr 1
    · unfold r
      field_simp
      ring
    · unfold θ
      field_simp
      ring
  have hmin : IsMinOn (s.model u) shapes v := by
    intro w _
    rw [he]
    exact (s.minimum h _ _ _).1
  refine ⟨⟨v,hv,hmin⟩,?_⟩
  intro w hw hm
  have hw' : s.model u w = s.Q s.X s.Y 0 := (le_antisymm (hm hv) (hmin hw)).trans he
  obtain ⟨_,hy,hz⟩ := (s.minimum h _ _ _).2 hw'
  have heq := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hu.ne'),?_⟩
  rw [bondAngle_eq hw,θ,← hy,mul_div_cancel₀ _ hb.ne',add_sub_cancel]

/-- An explicit error budget for transfer. The reference trial geometry c
need not be stationary. Both comparison hypotheses refer to the genuine
ten-electron variational infimum. They are not consequences of fitting. -/
theorem transfer {u R : ℝ} {c : Space} {U : Set Space}
    (hb : 0 < s.b)
    (hfit : ∀ x y z, s.Q x y z - s.Q s.X s.Y 0 ≤ 1500000 → s.θ y ∈ Ioo 104 105)
    (hc : c ∈ shapes) (bound : U ⊆ boundedShapes R)
    (inside : ∀ w ∈ U, s.model u w - s.Q s.X s.Y 0 ≤ 10^12*(value w-value c)+1500000)
    (outside : ∀ w ∈ shapes, w ∉ U → value c < value w) :
    (∃ w ∈ shapes, surface w (value w) ∧ IsMinOn value shapes w) ∧
    ∀ w ∈ shapes, IsMinOn value shapes w → bondAngle w ∈ Ioo 104 105 := by
  have hsub (w : Space) (hw : w ∈ shapes) (he : value w ≤ value c) : w ∈ U := by
    by_contra hn
    exact he.not_gt (outside w hw hn)
  refine ⟨minimum_of_confinement (B := R) hc (fun w hw he => (bound (hsub w hw he)).2),?_⟩
  intro w hw hm
  have he : value w ≤ value c := hm hc
  have hi := inside w (hsub w hw he)
  have hq : s.model u w - s.Q s.X s.Y 0 ≤ 1500000 := by linarith
  have ht := hfit _ _ _ hq
  rw [θ,mul_div_cancel₀ _ hb.ne',add_sub_cancel] at ht
  rw [bondAngle_eq hw]
  exact ht

end Stencil

end ShapeAnalysis.Schrodinger.Water.Fit
