import TriangleSimplicity.MomentDirection
import TriangleSimplicity.MomentPositive
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open Finset
variable {J K N : Table} {C : Constraint} {x y t : ℤ}

def constraint (a : List ℤ) : State →ₗ[ℝ] ℝ where
  toFun f := ∑ i ∈ ix 10, (row a i:ℝ)*coordM (valueZero Ω f) i
  map_add' := by
    intro f g
    simp [coordM,inner_add_left,mul_add,sum_add_distrib]
  map_smul' := by
    intro r f
    simp only [map_smul,coordM,real_inner_smul_left,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def cut (a : Constraint) := (constraint a.c).prod (constraint a.d)

private theorem sum_lemma (f : State) :
    let z := coordM (valueZero Ω f)
    (∑ i ∈ ix 10, ∑ j ∈ ix 10, (lowerZ J K N C x y t i j:ℝ)*z i*z j) =
    2000000000*((Znum x y t:ℝ)*(∑ i ∈ ix 10, ∑ j ∈ ix 10, (dirZ 9 J x y i j:ℝ)*z i*z j) +
      ((Rnum y:ℝ)-Znum x y t)*(∑ i ∈ ix 10, ∑ j ∈ ix 10, (dirZ 11 N x y i j:ℝ)*z i*z j))+
      (Rnum y:ℝ)*1000000*(20*((cut C f).1^2+(cut C f).2^2)-
        100000000*t*(∑ i ∈ ix 10, ∑ j ∈ ix 10, (K i j:ℝ)*z i*z j)) := by
  rw [show (cut C f).1 = (∑ i ∈ ix 10, (row C.c i:ℝ)*coordM (valueZero Ω f) i) by rfl,
    show (cut C f).2 = (∑ i ∈ ix 10, (row C.d i:ℝ)*coordM (valueZero Ω f) i) by rfl]
  simp only [sq,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold lowerZ
  push_cast; ring

def allowed (x y t : ℤ) := decide (500 ≤ x ∧ 0 < y ∧ 0 < t ∧ Znum x y t ≤ Rnum y)

private theorem mix_eq (hy : 0 < (y:ℝ)) :
    mix ((x:ℝ)/1000) ((y:ℝ)/1000000) ((t:ℝ)/20) =
      (Znum x y t:ℝ)/(Rnum y:ℝ) := by
  unfold mix coeff Znum Rnum
  push_cast
  rw [show max 1 (((x:ℝ)/1000)^2+y/1000000) =
      max 1000000 ((x:ℝ)*x+y)/1000000 by
    rw [div_eq_mul_inv (max _ _), max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000000⁻¹)]
    norm_num; ring_nf]
  field_simp
  ring

theorem certified_lower (a : invCheck 9 J) (b : invCheck 10 K) (c : invCheck 11 N)
    (d : psd (lowerZ J K N C x y t)) (ok : allowed x y t) (f : State) (hf : cut C f = 0) :
    (t:ℝ)/20*mass f ≤ form ((x:ℝ)/1000) (((x:ℝ)/1000)^2 + (y:ℝ)/1000000) f := by
  obtain ⟨hx,hy,ht,hz⟩ := of_decide_eq_true ok
  have hx' : (500:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hr : 0 < (Rnum y:ℝ) := by unfold Rnum; push_cast; positivity
  have hz' : (Znum x y t:ℝ) ≤ Rnum y := by exact_mod_cast hz
  have hu : mix ((x:ℝ)/1000) ((y:ℝ)/1000000) ((t:ℝ)/20) ≤ 1 := by
    rw [mix_eq hy']; exact (div_le_one hr).mpr hz'
  apply sub_nonneg.mp
  apply le_trans _ (lower ⟨by linarith,by positivity⟩ (by positivity) hu f)
  have he := d (coordM (valueZero Ω f))
  rw [sum_lemma f,← dir_eq a (by decide),← dir_eq c (by decide),← proj_pair b,
    real_inner_self_eq_norm_sq,hf,Prod.fst_zero,Prod.snd_zero] at he
  rw [mix_eq hy']
  have hp := hpos
  field_simp
  simp only [zero_mul]
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [he]

end TriangleSimplicity.Moments
