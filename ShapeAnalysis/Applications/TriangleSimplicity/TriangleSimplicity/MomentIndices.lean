import TriangleSimplicity.MomentCheck
import TriangleSimplicity.MomentEstimate
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

variable {n : ℕ} {i j : Id} {J : Table}

theorem key_iff : i ∈ keys n ↔ i.1+i.2 ≤ n := by
  obtain ⟨a,b⟩ := i
  induction n with
  | zero => simp [keys]
  | succ n ih =>
    rw [keys,List.mem_append,ih,List.mem_map]
    simp only [List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (h|⟨i,he,rfl,hf⟩) <;> omega
    · intro h
      by_cases he : a+b ≤ n
      · exact .inl he
      exact .inr ⟨a,by omega,rfl,by omega⟩

theorem key_unique (n) : (keys n).Nodup := by
  induction n with
  | zero => simp [keys]
  | succ n ih =>
    rw [keys,List.nodup_append]
    refine ⟨ih,List.Nodup.map (fun i j h => congrArg Prod.fst h) List.nodup_range,?_⟩
    intro i h k h' he
    subst k
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
    rw [key_iff] at h
    simp only at h
    omega

def ix (n : ℕ) : Finset Id := ⟨keys n,key_unique n⟩

theorem ix_iff : i ∈ ix n ↔ i.1+i.2 ≤ n := key_iff

theorem dot_eq (f g : Id → ℤ) (n) :
    dot f g (keys n) = ∑ i ∈ ix n, f i*g i := rfl

theorem inv_eq (ok : invCheck n J) (hi : i ∈ ix n) (hj : j ∈ ix n) :
    ∑ a ∈ ix n, gramZ n i a * J j a = if i=j then fac n else 0 := by
  rw [← dot_eq]
  exact of_decide_eq_true (ok i hi j hj)

theorem gram_eq (hi : i ∈ ix n) (hj : j ∈ ix n) :
    (gramZ n i j:ℝ)*h = (fac n:ℝ)*inner ℝ (m i.1 i.2) (m j.1 j.2) := by
  rw [ix_iff] at hi hj
  have hh : i.1+j.1+(i.2+j.2)+2 ≤ 2*n+2 := by omega
  have e : ((i.1+j.1+(i.2+j.2)+2).factorial:ℤ) ∣ fac n :=
    Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hh)
  have h₀ := Nat.factorial_pos (i.1+j.1+(i.2+j.2)+2)
  have hd : (0:ℝ) < (i.1+j.1+(i.2+j.2)+2).factorial := by exact_mod_cast h₀
  rw [gram,gramZ,integralZ,Int.cast_mul,Int.cast_mul,moment]
  push_cast
  have e₁ := congrArg (Int.cast (R := ℝ)) (Int.ediv_mul_cancel e)
  rw [Int.cast_mul,Int.cast_natCast] at e₁
  rw [(eq_div_iff hd.ne').mpr e₁]
  ring

end TriangleSimplicity.Moments
