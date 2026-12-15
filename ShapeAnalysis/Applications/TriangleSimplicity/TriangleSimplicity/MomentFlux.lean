import TriangleSimplicity.MomentGreen
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

def Bx (p : Plane) (a b : ℝ) := u p*a - u p*(u p*a+v p*b)
def By (p : Plane) (a b : ℝ) := v p*b - v p*(u p*a+v p*b)

structure Jet (f a b X Y L : H) : Prop where
  grad : Grad f a b
  field : ∀ᵐ p ∂Ω.measure, X p = Bx p (a p) (b p) ∧ Y p = By p (a p) (b p)
  x (i j) : inner ℝ X (m i j) = inner ℝ f (Lx i j)
  y (i j) : inner ℝ Y (m i j) = inner ℝ f (Ly i j)
  dual : ∀ {w g k}, Grad w g k → inner ℝ g X + inner ℝ k Y = inner ℝ w L

variable {f a b U D L w g k A B l : H}

theorem Jet.add (e : Jet f a b U D L) (t : Jet w g k A B l) :
    Jet (f+w) (a+g) (b+k) (U+A) (D+B) (L+l) where
  grad := by
    constructor <;> intro i j <;> simp only [inner_add_left] <;>
      linarith only [e.grad.x i j,e.grad.y i j,t.grad.x i j,t.grad.y i j]
  field := by
    filter_upwards [e.field,t.field,Lp.coeFn_add U A,Lp.coeFn_add D B,
      Lp.coeFn_add a g,Lp.coeFn_add b k] with p hp hq e₁ e₂ e₃ e₄
    simp only [e₁,e₂,e₃,e₄,Pi.add_apply,hp.1,hp.2,hq.1,hq.2,Bx,By]
    constructor <;> ring
  x i j := by rw [inner_add_left,inner_add_left,e.x,t.x]
  y i j := by rw [inner_add_left,inner_add_left,e.y,t.y]
  dual h := by
    simp only [inner_add_right]
    linarith only [e.dual h,t.dual h]

theorem Jet.smul (e : Jet f a b U D L) (c : ℝ) :
    Jet (c • f) (c • a) (c • b) (c • U) (c • D) (c • L) where
  grad := by
    constructor <;> intro i j <;> simp only [real_inner_smul_left,← mul_sub,e.grad.x,e.grad.y]
  field := by
    filter_upwards [e.field,Lp.coeFn_smul c U,Lp.coeFn_smul c D,
      Lp.coeFn_smul c a,Lp.coeFn_smul c b] with p hp e₁ e₂ e₃ e₄
    simp only [e₁,e₂,e₃,e₄,Pi.smul_apply,smul_eq_mul,hp.1,hp.2,Bx,By]
    constructor <;> ring
  x i j := by rw [real_inner_smul_left,real_inner_smul_left,e.x]
  y i j := by rw [real_inner_smul_left,real_inner_smul_left,e.y]
  dual h := by simp only [real_inner_smul_right,← mul_add,e.dual h]

theorem monoJet (i j) : Jet (m i j) (dx i j) (dy i j) (Xcol i j) (Ycol i j) (imageL i j) where
  grad := polynomial i j
  field := by
    unfold Xcol Ycol dx dy
    filter_upwards [Lp.coeFn_sub ((i:ℝ) • m i j) (((i:ℝ)+j) • m (i+1) j),
      Lp.coeFn_sub ((j:ℝ) • m i j) (((i:ℝ)+j) • m i (j+1)),
      Lp.coeFn_smul (i:ℝ) (m i j),Lp.coeFn_smul (j:ℝ) (m i j),
      Lp.coeFn_smul ((i:ℝ)+j) (m (i+1) j),Lp.coeFn_smul ((i:ℝ)+j) (m i (j+1)),
      Lp.coeFn_smul (i:ℝ) (m (i-1) j),Lp.coeFn_smul (j:ℝ) (m i (j-1)),
      value i j,value (i+1) j,value i (j+1),value (i-1) j,value i (j-1)]
      with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    simp only [h₁,h₂,Pi.sub_apply,h₃,h₄,h₅,h₆,h₇,h₈,Pi.smul_apply,smul_eq_mul,
      h₉,h₁₀,h₁₁,h₁₂,h₁₃,Bx,By,pow2]
    cases i <;> cases j <;> simp only [Nat.succ_sub_one,pow_succ,Nat.cast_zero] <;>
      constructor <;> ring
  x := flux_x i j
  y := flux_y i j
  dual e := e.dual i j

theorem zeroJet : Jet 0 0 0 0 0 0 := by simpa using (monoJet 0 0).smul 0

theorem jet_of_mem {n : ℕ} (hf : f ∈ P (n+1)) :
    ∃ a b X Y L, Jet f a b X Y L ∧ L - rate (n+1) • f ∈ P n := by
  induction hf using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,j,he,rfl⟩ := hq
    refine ⟨_,_,_,_,_,monoJet i j,?_⟩
    have ha : dx i j ∈ P n := by
      cases i
      · simp [dx]
      · exact (P n).smul_mem _ (mem (by omega))
    have hb : dy i j ∈ P n := by
      cases j
      · simp [dy]
      · exact (P n).smul_mem _ (mem (by omega))
    have hm : (rate (i+j)-rate (n+1)) • m i j ∈ P n := by
      rcases he.eq_or_lt with h|h
      · rw [h,sub_self,zero_smul]; exact (P n).zero_mem
      · exact (P n).smul_mem _ (mem (by omega))
    have e := (P n).sub_mem ((P n).sub_mem hm ((P n).smul_mem (i:ℝ) ha))
      ((P n).smul_mem (j:ℝ) hb)
    rw [sub_smul] at e
    unfold imageL
    convert e using 1
    abel
  | zero => exact ⟨_,_,_,_,_,zeroJet,by simp⟩
  | add f q _ _ h t =>
    obtain ⟨a,b,X,Y,L,e,l⟩ := h
    obtain ⟨c,d,U,V,F,g,j⟩ := t
    refine ⟨_,_,_,_,_,e.add g,?_⟩
    rw [smul_add,add_sub_add_comm]
    exact (P n).add_mem l j
  | smul r p _ h =>
    obtain ⟨a,b,X,Y,L,e,l⟩ := h
    refine ⟨_,_,_,_,_,e.smul r,?_⟩
    rw [smul_comm (rate _) r,← smul_sub]
    exact (P n).smul_mem r l

end TriangleSimplicity.Moments
