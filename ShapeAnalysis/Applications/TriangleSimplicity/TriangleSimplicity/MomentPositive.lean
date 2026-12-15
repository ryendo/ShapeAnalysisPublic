import TriangleSimplicity.MomentIndices
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open Finset

def psd (M : Table) : Prop := ∀ z : Id → ℝ,
  0 ≤ ∑ i ∈ ix 10, ∑ j ∈ ix 10, (M i j:ℝ)*z i*z j

theorem schur (A : Table) (z : Id → ℝ) :
    0 ≤ ∑ i ∈ ix 10, ∑ j ∈ ix 10, (dot (A i) (A j) (keys 10):ℝ)*z i*z j := by
  simp only [dot_eq,Int.cast_sum,Int.cast_mul,sum_mul]
  have e : ∀ i, (∑ j ∈ ix 10, ∑ k ∈ ix 10, (A i k:ℝ)*A j k*z i*z j) =
      ∑ k ∈ ix 10, ∑ j ∈ ix 10, (A i k:ℝ)*A j k*z i*z j := fun _ => sum_comm
  simp_rw [e]
  rw [sum_comm]
  apply sum_nonneg
  intro k _
  convert sq_nonneg (∑ i ∈ ix 10, (A i k:ℝ)*z i) using 1
  rw [sq,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def S : ℝ := (scaleZ:ℝ)^2
def F : ℝ := (reserve:ℝ)*S

private theorem local_bound {m d c : ℤ}
    (h : 100*|scaleZ^2*(m-d)-c| ≤ reserve*scaleZ^2) (u v : ℝ) :
    c*u*v ≤ S*m*u*v-S*d*u*v + F/200*(u^2+v^2) := by
  have e := (Int.cast_le (R := ℝ)).mpr h
  push_cast at e
  have a := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 100)).trans e)
    (sq_nonneg (u-v))
  have b := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num : (0:ℝ) ≤ 100)).trans e)
    (sq_nonneg (u+v))
  unfold F S
  linarith only [a,b]

theorem sign_ok {M A} (h : signCheck M A) : psd M := by
  intro z
  have e := (schur A z).trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    local_bound (m := M i j) (d := if i=j then reserve else 0)
      (c := dot (A i) (A j) (keys 10))
      (of_decide_eq_true (h i hi j hj))
      (z i) (z j))
  have hn : (ix 10).card = 66 := by decide +kernel
  have he (i) (hi : i ∈ ix 10) :
      (∑ j ∈ ix 10, S*((if i=j then reserve else 0:ℤ):ℝ)*z i*z j) = F * z i ^ 2 := by
    rw [sum_eq_single_of_mem i hi (by intro j _ h; simp [Ne.symm h])]
    simp [F]; ring
  simp only [sum_add_distrib,sum_sub_distrib,mul_add] at e
  rw [sum_congr rfl he] at e
  have h₁ : (∑ i ∈ ix 10, ∑ j ∈ ix 10, F/200*z i^2) =
      66*(F/200)*(∑ i ∈ ix 10, z i^2) := by
    simp only [sum_const,hn,nsmul_eq_mul,← mul_sum]
    norm_num; ring
  have h₂ : (∑ i ∈ ix 10, ∑ j ∈ ix 10, F/200*z j^2) =
      66*(F/200)*(∑ i ∈ ix 10, z i^2) := by
    rw [sum_comm]; exact h₁
  rw [h₁,h₂,← mul_sum] at e
  have hp : 0 < S := by norm_num [S,scaleZ]
  have hf : 0 < F := mul_pos (by norm_num [reserve]) hp
  apply nonneg_of_mul_nonneg_right _ hp
  simp only [mul_sum,← mul_assoc]
  have ht := mul_nonneg hf.le (sum_nonneg (s := ix 10) (fun i _ => sq_nonneg (z i)))
  linarith only [e,ht]

end TriangleSimplicity.Moments
