import TriangleSimplicity.MomentEntries
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

def plane (C : Constraint) : (ℝ × ℝ) →ₗ[ℝ] State where
  toFun w := w.1 • trial C.c + w.2 • trial C.d
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' := by
    intro a b
    simp [smul_add,smul_smul]

theorem bil_sum (x y t : ℝ) (p q : State) (u v : ℝ) :
    bil x y t (u • p + v • q) (u • p + v • q) =
    u^2*bil x y t p p + 2*u*v*bil x y t p q + v^2*bil x y t q q := by
  have e := bil_symm x y t p q
  simp only [bil,map_add,map_smul,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right] at *
  linear_combination -u*v*e

theorem strict {a b c u v : ℝ} (ha : 0 < a) (hd : b*b < a*c)
    (hne : (u,v) ≠ (0,0)) : 0 < u^2*a + 2*u*v*b + v^2*c := by
  by_cases e : v = 0
  · have h : u ≠ 0 := fun hu => hne (by rw [hu,e])
    rw [e]
    simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero]
    positivity
  apply pos_of_mul_pos_right _ ha.le
  linarith only [sq_nonneg (a*u+b*v),mul_lt_mul_of_pos_right hd (sq_pos_of_ne_zero e)]

variable {x y t : ℤ} {C : Constraint} {a b c : Entries}

def Wins (C : Constraint) (x y t : ℤ) : Prop :=
  ∀ w, w ≠ 0 → 0 < bil ((x:ℝ)/1000) ((y:ℝ)/1000000) ((t:ℝ)/20) (plane C w) (plane C w)

theorem upper_ok (ea : entries C.c C.c = a) (eb : entries C.c C.d = b)
    (ec : entries C.d C.d = c) (ok : bound x y t a b c) : Wins C x y t := by
  obtain ⟨ha,hd⟩ := of_decide_eq_true ok
  have hr : 0 < (slack x y t a:ℝ) := by exact_mod_cast ha
  have hd' : (slack x y t b:ℝ)*slack x y t b < (slack x y t a:ℝ)*slack x y t c := by
    exact_mod_cast hd
  rintro ⟨u,v⟩ hn
  have h₀ := mul_pos (strict hr hd' (show (u,v) ≠ (0,0) from hn)) hpos
  rw [← ea,← eb,← ec,add_mul,add_mul,mul_assoc _ _ h,mul_assoc _ _ h,mul_assoc _ _ h,
      slack_eq,slack_eq,slack_eq] at h₀
  have hf : 0 < (fac 7:ℝ) := by unfold fac; push_cast; positivity
  change 0 < bil _ _ _ (u • trial C.c + v • trial C.d) (u • trial C.c + v • trial C.d)
  rw [bil_sum]
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 1000000*(fac 7:ℝ) by positivity)
  linarith only [h₀]

theorem Wins.inj (h : Wins C x y t) : Function.Injective (plane C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  by_contra hn
  have hp := h w hn
  simp [hw,bil] at hp

theorem Wins.le (h : Wins C x y t) (w) :
    form ((x:ℝ)/1000) (((x:ℝ)/1000)^2+(y:ℝ)/1000000) (plane C w) ≤
      ((t:ℝ)/20-0.05)*mass (plane C w) := by
  apply sub_nonneg.mp
  rw [← bil_diag]
  by_cases hw : w = 0
  · simp [hw,bil]
  exact (h w hw).le

end TriangleSimplicity.Moments
