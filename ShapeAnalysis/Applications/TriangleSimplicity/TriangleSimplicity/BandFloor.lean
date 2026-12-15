import TriangleSimplicity.BandCheck
import TriangleSimplicity.Fibre
noncomputable section
open Real Set MeasureTheory ShapeAnalysis ShapeAnalysis.Triangle
open scoped ContDiff
namespace TriangleSimplicity.Band

open Fibre
variable {s : Spec} {d z : ℝ} {x m v : ℤ}

def Spec.L (s : Spec) := (s.b:ℝ)/10
def Spec.U (s : Spec) := ((s.b:ℝ)-1)/10
def V (v : ℤ) := (v:ℝ)/100000
def loss (s : Spec) (v : ℤ) := -(s.hi:ℝ)*(min v 0:ℤ)/2960000000

structure Active (s : Spec) (d : ℝ) : Prop where
  ok : s.ok
  pos : 0 < d
  lo : (s.lo:ℝ)/1000 ≤ d
  hi : d ≤ (s.hi:ℝ)/1000

theorem Active.tail (h : Active s d) (hv : -10000*s.b ≤ v) :
    0 ≤ loss s v ∧ loss s v ≤ 1 ∧
      -min (V v) 0 ≤ loss s v * (3*π^2/d) := by
  have hd := h.pos
  have hu := h.hi
  have hh : 0 < (s.hi:ℝ) := by linarith
  have hb : (s.b:ℝ)*s.hi < 296000 := by exact_mod_cast (of_decide_eq_true h.ok).2.2.2
  have hp : 0 ≤ (s.b:ℝ) := by exact_mod_cast (of_decide_eq_true h.ok).2.2.1.le
  have hv' : -10000*(s.b:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hn : 0 ≤ -((min v 0:ℤ):ℝ) := by simp
  have hm : -((min v 0:ℤ):ℝ) ≤ 10000*(s.b:ℝ) := by
    push_cast; rw [neg_le]; apply le_min <;> linarith
  unfold loss
  refine ⟨by rw [neg_mul,← mul_neg]; positivity,?_,?_⟩
  · linarith only [hb,mul_le_mul_of_nonneg_left hm hh.le]
  have pi : (3.1415:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le _
  have hm' : min (V v) 0 = ((min v 0:ℤ):ℝ)/100000 := by
    unfold V; push_cast
    rcases le_total (v:ℝ) 0 with e|e
    · rw [min_eq_left e,min_eq_left (by linarith)]
    rw [min_eq_right e,min_eq_right (by linarith),zero_div]
  rw [hm',← mul_div_assoc,le_div_iff₀ hd]
  have hh' : 29600*d ≤ (s.hi:ℝ)*(3*π^2) := by
    linarith only [hu,mul_le_mul_of_nonneg_left pi hh.le,hh]
  linarith only [mul_le_mul_of_nonneg_left hh' hn]

def base (d z : ℝ) := 9.86*z*(2-d*z)/(1-d*z)^2

theorem base_mono {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (h : a ≤ d) (u : t ≤ z)
    (hz : d*z < 1) : base a t ≤ base d z := by
  have ht' := mul_le_mul h u ht (ha.trans h)
  unfold base
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num))
    (Ritz.factor ht' hz) (div_nonneg (by linarith) (sq_nonneg _)) (by linarith)

theorem active_floor (h : Active s d) (e : floorOK s x m v) (hx : 0 ≤ x)
    (hu : (x:ℝ)/m ≤ z) (hz : d*z < 1) :
    s.L + V v ≤ (1-loss s v)*base d z := by
  obtain ⟨hm,hv,ht⟩ := of_decide_eq_true e
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha : 0 ≤ (s.lo:ℝ) := by exact_mod_cast (of_decide_eq_true h.ok).1
  have hn : 0 ≤ (x:ℝ)/m := by positivity
  have hl : (s.lo:ℝ)/1000*((x:ℝ)/m) < 1 :=
    lt_of_le_of_lt (mul_le_mul h.lo hu hn h.pos.le) hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (base_mono (by positivity) hn h.lo hu hz) (sub_nonneg.mpr (h.tail hv).2.1))
  have he : (s.lo:ℝ)*x < 1000*(m:ℝ) := by field_simp at hl; linarith
  have he' : s.lo*x < 1000*m := by exact_mod_cast he
  have ht' := (Int.cast_le (R := ℝ)).mpr (ht.resolve_left he'.not_ge)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_ofNat] at ht'
  unfold Spec.L V base loss
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hl))]
  field_simp
  linarith only [ht']

end TriangleSimplicity.Band
