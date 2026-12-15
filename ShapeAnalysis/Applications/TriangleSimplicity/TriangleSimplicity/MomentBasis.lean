import TriangleSimplicity.MomentMetric
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

open ClosedDomain
abbrev H := EuclideanL2 Ω

def u (p : Plane) := p 0-p 1/(2*h)
def v (p : Plane) := p 1/h
def pow2 (i j : ℕ) (p : Plane) := u p ^ i * v p ^ j
theorem smooth (i j) : ContDiff ℝ ∞ (pow2 i j) := by unfold pow2 u v; fun_prop
def mon (i j : ℕ) : C(X,ℝ) := ⟨fun p => pow2 i j p,
  (smooth i j).continuous.comp continuous_subtype_val⟩
def m (i j : ℕ) : H := toL2 Ω (mon i j)
theorem value (i j) : ⇑(m i j) =ᵐ[Ω.measure] pow2 i j := agrees Ω _ _ (fun _ => rfl)

def P (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ {q | ∃ i j, i+j ≤ n ∧ q = m i j}

theorem mem {i j n} (h : i+j ≤ n) : m i j ∈ P n :=
  Submodule.subset_span ⟨i,j,h,rfl⟩

theorem nested {i j} (h : i ≤ j) : P i ≤ P j :=
  Submodule.span_le.mpr (by rintro _ ⟨a,b,he,rfl⟩; exact mem (he.trans h))

instance finite (n : ℕ) : FiniteDimensional ℝ (P n) := by
  apply FiniteDimensional.span_of_finite
  apply (Set.finite_range (fun z : Fin (n+1) × Fin (n+1) => m z.1 z.2)).subset
  rintro _ ⟨i,j,h,rfl⟩
  exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩

def proj (n : ℕ) := (P n).starProjection
theorem proj_mem (n) (f : H) : proj n f ∈ P n :=
  ((P n).orthogonalProjectionOnto f).property

theorem project {n} {q : H} (hq : q ∈ P n) (f : H) :
    inner ℝ (proj n f) q = inner ℝ f q := by
  have e := ((P n).mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal f) q hq
  rw [inner_sub_left] at e
  exact (sub_eq_zero.mp e).symm

def algebra : Subalgebra ℝ C(X,ℝ) where
  carrier := Submodule.span ℝ (range (fun z : ℕ × ℕ => mon z.1 z.2))
  mul_mem' := by
    let L := Submodule.span ℝ (range (fun z : ℕ × ℕ => mon z.1 z.2))
    intro a b ha hb
    change a ∈ L at ha
    change b ∈ L at hb
    change a*b ∈ L
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [add_mul]; exact L.add_mem ha hc
    | smul c a _ ha => rw [smul_mul_assoc]; exact L.smul_mem _ ha
    | mem a ha =>
      obtain ⟨⟨i,j⟩,rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | zero => simp
      | add b c _ _ hb hc => rw [mul_add]; exact L.add_mem hb hc
      | smul c a _ ha => rw [mul_smul_comm]; exact L.smul_mem _ ha
      | mem b hb =>
        obtain ⟨⟨k,l⟩,rfl⟩ := hb
        apply Submodule.subset_span
        refine ⟨(i+k,j+l),?_⟩
        ext p
        simp [mon,pow2,pow_add]
        ring
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  algebraMap_mem' := by
    intro c
    have e : algebraMap ℝ C(X,ℝ) c = c • mon 0 0 := by ext p; simp [mon,pow2]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0,0),rfl⟩)

theorem separates : algebra.SeparatesPoints := by
  have inc (i j) : mon i j ∈ algebra := Submodule.subset_span ⟨(i,j),rfl⟩
  intro a b hne
  by_cases e : mon 1 0 a = mon 1 0 b
  · refine ⟨_,⟨_,inc 0 1,rfl⟩,fun h' => hne ?_⟩
    simp only [mon,ContinuousMap.coe_mk,pow2,u,v,pow_one,pow_zero,mul_one,one_mul] at e h'
    have hy := (div_left_inj' hpos.ne').mp h'
    rw [hy] at e
    apply Subtype.ext
    ext i
    fin_cases i
    · exact sub_left_inj.mp e
    · exact hy
  exact ⟨_,⟨_,inc 1 0,rfl⟩,e⟩

theorem algebra_mem {q : C(X,ℝ)} (h : q ∈ algebra) : ∃ n, toL2 Ω q ∈ P n := by
  change q ∈ Submodule.span ℝ (range (fun z : ℕ × ℕ => mon z.1 z.2)) at h
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨i,j⟩,rfl⟩ := ha
    exact ⟨i+j,mem le_rfl⟩
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    rw [map_add]
    exact ⟨max i j,(P _).add_mem (nested (le_max_left i j) hi) (nested (le_max_right i j) hj)⟩
  | smul c a _ ha =>
    obtain ⟨i,hi⟩ := ha
    rw [map_smul]
    exact ⟨i,(P _).smul_mem _ hi⟩

theorem dense {s : Set H} (hs : IsClosed s) (h : ∀ n, (P n : Set H) ⊆ s) (f : H) :
    f ∈ s := by
  have hc (g : C(X,ℝ)) : toL2 Ω g ∈ s := by
    have ha : g ∈ closure (algebra : Set C(X,ℝ)) :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ separates g
    exact closure_minimal (s := (algebra : Set C(X,ℝ))) (t := toL2 Ω ⁻¹' s)
      (fun q hq => let ⟨n,hn⟩ := algebra_mem hq; h n hn)
      (hs.preimage (toL2 Ω).continuous) ha
  let K := LinearMap.range (toL2 Ω).toLinearMap
  have hk : K.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
    intro z hz
    exact Equi.total z (fun r m n => (K.mem_orthogonal' _).mp hz _ ⟨fn r m n,rfl⟩)
  have hf : f ∈ K.topologicalClosure := by rw [hk]; trivial
  exact closure_minimal (s := (K : Set H)) (by rintro _ ⟨a,rfl⟩; exact hc a) hs hf

end TriangleSimplicity.Moments
