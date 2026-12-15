import TriangleSimplicity.MomentFlux
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi


def Perp (n : ℕ) (f : H) : Prop := ∀ q ∈ P n, inner ℝ f q = 0
variable {n r : ℕ} {f a b U D L : H}

theorem Jet.columns (e : Jet f a b U D L) (hf : Perp (n+1) f) :
    Perp n U ∧ Perp n D := by
  suffices h : ∀ q ∈ P n, inner ℝ U q = 0 ∧ inner ℝ D q = 0 from
    ⟨fun q hq => (h q hq).1,fun q hq => (h q hq).2⟩
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i,j,he,rfl⟩ := h
    rw [e.x,e.y]
    exact ⟨hf _ ((P _).sub_mem ((P _).smul_mem _ (mem (by omega)))
      ((P _).smul_mem _ (mem (by omega)))),
      hf _ ((P _).sub_mem ((P _).smul_mem _ (mem (by omega)))
      ((P _).smul_mem _ (mem (by omega))))⟩
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_right,hx.1,hy.1,hx.2,hy.2,add_zero,and_self]
  | smul c x _ hx => simp [real_inner_smul_right,hx]

theorem Jet.perp (e : Jet f a b U D L) (hf : Perp n f) : Perp n L := by
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i,j,he,rfl⟩ := h
    rw [real_inner_comm,← e.dual (polynomial i j)]
    have hx : inner ℝ (dx i j) U = 0 := by
      cases i with
      | zero => simp [dx]
      | succ i =>
        rw [dx,real_inner_smul_left,real_inner_comm,Nat.succ_sub_one,e.x,hf]
        · simp
        unfold Lx
        exact (P _).sub_mem ((P _).smul_mem _ (mem (by omega))) ((P _).smul_mem _ (mem (by omega)))
    have hy : inner ℝ (dy i j) D = 0 := by
      cases j with
      | zero => simp [dy]
      | succ j =>
        rw [dy,real_inner_smul_left,real_inner_comm,Nat.succ_sub_one,e.y,hf]
        · simp
        unfold Ly
        exact (P _).sub_mem ((P _).smul_mem _ (mem (by omega))) ((P _).smul_mem _ (mem (by omega)))
    rw [hx,hy,add_zero]
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
  | smul c x _ hx => simp [real_inner_smul_right,hx]

theorem layer (hf : f ∈ P (n+1)) (he : Perp n f) :
    ∃ a b U D, Jet f a b U D (rate (n+1) • f) := by
  obtain ⟨a,b,U,D,L,e,hl⟩ := jet_of_mem hf
  have eq : L = rate (n+1) • f := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,real_inner_smul_left,e.perp he _ hl,he _ hl,mul_zero,sub_zero]
  rw [← eq]
  exact ⟨_,_,_,_,e⟩

theorem poly_gap (hr : r ≤ n) (hf : f ∈ P n) (he : Perp r f) :
    ∃ a b U D L, Jet f a b U D L ∧ L ∈ P n ∧
      rate (r+1)*inner ℝ f f ≤ inner ℝ f L := by
  induction n,hr using Nat.le_induction generalizing f with
  | base =>
    have eq : f = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (he _ hf)
    subst f
    exact ⟨_,_,_,_,_,zeroJet,by simp⟩
  | succ n hn ih =>
    let q := proj n f
    let w := f - q
    have hq : q ∈ P n := proj_mem n f
    have hw : w ∈ P (n+1) := (P _).sub_mem hf (nested (by omega) hq)
    have hq' : Perp r q := fun z hz => (project (nested hn hz) f).trans (he z hz)
    have hw' : Perp n w := by
      intro z hz
      rw [show w = f - proj n f by rfl,inner_sub_left,project hz,sub_self]
    obtain ⟨a,b,U,D,L,e,l,h⟩ := ih hq hq'
    obtain ⟨a',b',U',D',e'⟩ := layer hw hw'
    rw [show f = q+w from by unfold w; abel]
    refine ⟨_,_,_,_,_,e.add e',(P _).add_mem (nested (by omega) l)
      ((P _).smul_mem _ hw),?_⟩
    have hr' : rate (r+1) ≤ rate (n+1) := by
      unfold rate
      gcongr
    have hwq := hw' q hq
    have hqw := (real_inner_comm w q).trans hwq
    simp only [inner_add_left,inner_add_right,real_inner_smul_right,hwq,hqw,hw' _ l]
    linarith only [h,mul_le_mul_of_nonneg_right hr' (real_inner_self_nonneg (x := w))]

end TriangleSimplicity.Moments
