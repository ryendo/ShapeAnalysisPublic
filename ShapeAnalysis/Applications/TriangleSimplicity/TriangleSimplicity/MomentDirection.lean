import TriangleSimplicity.MomentShift
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open Finset
def next (d : Bool) := if d then dyZ else dxZ
def drv (d : Bool) := if d then e1 else e0
def mult (d : Bool) (i : Id) : ℝ := if d then (i.2:ℝ)+1 else (i.1:ℝ)+1
def part (d : Bool) (n : ℕ) (i : Id) (r : ℝ) :=
  if (next d i).1+(next d i).2 ≤ n then r else 0

theorem shift (f : State) (g : Id → ℝ) {n : ℕ} (hn : n ≤ 11) (d : Bool) :
    (∑ i ∈ ix n, coordM (dir (drv d) f) i * g i) =
      ∑ i ∈ ix 10, coordM (valueZero Ω f) i * (-mult d i) * part d n i (g (next d i)) := by
  cases d
  · exact shift_x f g hn
  · exact shift_y f g hn

theorem shift₁ (f : State) (g : Id → ℝ) {n : ℕ} (hn : n ≤ 11) (d : Bool) :
    (∑ i ∈ ix n, coordM (dir (drv d) f) i * g i) =
      ∑ i ∈ ix 10, coordM (valueZero Ω f) i * (-mult d i) *
        (if (next d i).1+(next d i).2 ≤ n then g (next d i) else 0) := shift f g hn d

theorem projected {J n} (hJ : invCheck n J) (hn : n ≤ 11) (f : State) (d e : Bool) :
    h*inner ℝ (proj n (dir (drv d) f)) (proj n (dir (drv e) f)) =
      ∑ i ∈ ix 10, ∑ j ∈ ix 10, (atDegree n J (next d i) (next e j):ℝ) *
        mult d i * mult e j * coordM (valueZero Ω f) i * coordM (valueZero Ω f) j := by
  let z := coordM (valueZero Ω f)
  let b := coordM (dir (drv e) f)
  let g := fun i => ∑ j ∈ ix n, b j*(J i j:ℝ)
  rw [proj_pair hJ]
  have eq (i) : (∑ j ∈ ix n, (J i j:ℝ)*coordM (dir (drv d) f) i*b j) =
      coordM (dir (drv d) f) i*g i := by
    unfold g
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl (fun i _ => eq i),shift₁ f g hn d]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (next d i).1+(next d i).2 ≤ n
  · rw [if_pos hi,show g (next d i) = _ from
      shift₁ f (fun k => (J (next d i) k:ℝ)) hn e,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold atDegree
    by_cases hj : (next e j).1+(next e j).2 ≤ n <;> simp [hi,hj]; ring
  simp [hi,atDegree]

theorem dir_eq {J n} (hJ : invCheck n J) (hn : n ≤ 11) (f : State) (x y : ℤ) :
    1000000*h*observed n ((x:ℝ)/1000) ((y:ℝ)/1000000) f =
    ∑ i ∈ ix 10, ∑ j ∈ ix 10, (dirZ n J x y i j:ℝ) *
      coordM (valueZero Ω f) i * coordM (valueZero Ω f) j := by
  let a := proj n (dir e0 f)
  let b := proj n (dir e1 f)
  have he : 1000000*h*observed n ((x:ℝ)/1000) ((y:ℝ)/1000000) f =
      ((x:ℝ)*x+y)*(h*inner ℝ a a) -
      1000*x*((h*inner ℝ a b)+(h*inner ℝ b a)) + 1000000*(h*inner ℝ b b) := by
    rw [real_inner_comm a b]
    unfold a b observed Q
    ring
  rw [he]
  have p := projected hJ hn f
  simp only [a,b,← show drv false = e0 from rfl,← show drv true = e1 from rfl,
    p,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [dirZ,next,mult,if_false,if_true,Bool.false_eq_true]
  push_cast; ring

end TriangleSimplicity.Moments
