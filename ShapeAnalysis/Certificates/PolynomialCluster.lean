import ShapeAnalysis.Spectrum.ProjectionGap
import ShapeAnalysis.Certificates.ResidualIndex
import ShapeAnalysis.Certificates.Temple

/-! Rank bounds from reusable polynomial moment matrices on a rational triangle. -/
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM.Reference.Poly
open Verified

/-- Polarized moments in the order mass, weak energy and squared load. -/
def crossMoments (d : ℕ) (p g q h : Terms) : Moments :=
  ⟨gram d p q, gram d g q, gram d g h⟩

/-- Only the upper triangle of the table is used. -/
structure Family (n : ℕ) where
  d : ℕ
  op : Operator
  q : Fin n → Terms
  table : Fin n → Fin n → Moments

namespace Family
variable {n : ℕ} (F : Family n) (T : RatTriangle)

def field (i : Fin n) := shift 0 0 F.op.s (trial (F.q i))
def load (i : Fin n) := F.op.load (trial (F.q i))

structure Valid : Prop where
  operator : F.op.valid T
  degrees : ∀ i, fits F.d (F.field i) ∧ fits F.d (F.load i)
  integrals : ∀ i j, i ≤ j →
    crossMoments F.d (F.field i) (F.load i) (F.field j) (F.load j) = F.table i j

def Factors (a b : ℚ) (C : LDL n) : Prop :=
  ∀ i j, i ≤ j → (F.table i j).test a b = C.entry i j

private theorem swap (C : LDL n) (i j : Fin n) : C.entry i j = C.entry j i := by
  rw [LDL.entry,LDL.entry,Finset.inter_comm]
  apply Finset.sum_congr rfl
  intro k _
  ring

variable {F T}

private theorem scaled_pair (h : F.Valid T)
    {u : Fin n → zeroGraph T.frame.dom} {g : Fin n → EuclideanL2 T.frame.dom}
    (he : ∀ i w, inner ℝ (gradZero T.frame.dom (u i)) (gradZero T.frame.dom w) =
      inner ℝ (g i) (valueZero T.frame.dom w))
    (hx : ∀ i, ⇑(valueZero T.frame.dom (u i)) =ᵐ[T.frame.dom.measure]
      eval (F.field i) ∘ T.toTriangle.symm)
    (hy : ∀ i, ⇑(g i) =ᵐ[T.frame.dom.measure] eval (F.load i) ∘ T.toTriangle.symm)
    {a b : ℚ} {C : LDL n} (hc : F.Factors a b C) (i j : Fin n) :
    inner ℝ (g i - (a:ℝ) • valueZero T.frame.dom (u i))
      (g j - (b:ℝ) • valueZero T.frame.dom (u j)) =
    SpecGeo.Pullback.jac T.toTriangle.symm / (scale F.d : ℝ) * (C.entry i j : ℝ) := by
  let x := fun i => valueZero T.frame.dom (u i)
  have hs (i j) : inner ℝ (x i) (g j) = inner ℝ (g i) (x j) := by
    unfold x
    rw [real_inner_comm,← he,← he,real_inner_comm]
  have ht (i j) (hij : i ≤ j) :
      inner ℝ (g i) (g j) - ((a:ℝ)+b) * inner ℝ (g i) (x j) +
        a * (b:ℝ) * inner ℝ (x i) (x j) =
        SpecGeo.Pullback.jac T.toTriangle.symm / (scale F.d : ℝ) * (C.entry i j : ℝ) := by
    have hm := T.scaled_inner (h.degrees i).1 (h.degrees j).1 (hx i) (hx j)
    have hw := T.scaled_inner (h.degrees i).2 (h.degrees j).2 (hy i) (hy j)
    have hg := T.scaled_inner (h.degrees i).2 (h.degrees j).1 (hy i) (hx j)
    have hp : (0:ℝ) < scale F.d := by unfold scale; positivity
    rw [← hc i j hij,← h.integrals i j hij,div_mul_eq_mul_div,eq_div_iff hp.ne']
    simp only [Moments.test,crossMoments,x]
    push_cast
    linear_combination hw - ((a:ℝ)+b) * hg + (a:ℝ)*b * hm
  change inner ℝ (g i - (a:ℝ) • x i) (g j - (b:ℝ) • x j) = _
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hs]
  rcases le_total i j with hij|hji
  · rw [← ht i j hij]
    ring
  · rw [swap C i j,← ht j i hji,real_inner_comm (g j) (g i),
      real_inner_comm (x j) (x i),← hs j i,real_inner_comm (g i) (x j)]
    ring

theorem count (h : F.Valid T) {a b : ℚ} (hab : a < b) {C : LDL n} (hc : F.Factors a b C) :
    (SpecGeo.compactProblem T.frame.dom).countLE a + C.count ≤
      (SpecGeo.compactProblem T.frame.dom).countLT b := by
  choose u g he hx hy using fun i => T.poly_solution h.operator (F.q i)
  have hs : 0 < SpecGeo.Pullback.jac T.toTriangle.symm / (scale F.d : ℝ) :=
    div_pos (SpecGeo.Pullback.jac_pos _) (by unfold scale; positivity)
  exact Cluster.ldl_count (SpecGeo.compactProblem T.frame.dom) u g (by exact_mod_cast hab) hs
    he C (scaled_pair h he hx hy hc)

/-- One family may be reused for different ranks and exterior shifts.
Neither an exact multiplicity nor a gap inside the cluster is assumed. -/
theorem enclose (h : F.Valid T) (k : SpectralIndex) (p m : ℕ) (a b l u : ℚ)
    (L U : LDL n)
    (hp : ∀ h : 0 < p, Triangle.eigenvalue T.frame.triangle ⟨p,h⟩ ≤ (a:ℝ))
    (hm : (b:ℝ) ≤ Triangle.eigenvalue T.frame.triangle ⟨m+1,by omega⟩)
    (hl : F.Factors l b L) (hu : F.Factors a u U)
    (hi : l < b ∧ a < u ∧ m < k.val + L.count ∧ k.val ≤ p + U.count) :
    Triangle.eigenvalue T.frame.triangle k ∈ Ioo (l:ℝ) (u:ℝ) :=
  SpecGeo.ranked_of_counts T.frame.dom k hp hm (count h hi.1 hl) (count h hi.2.1 hu)
    hi.2.2.1 hi.2.2.2

/-- The given polynomial represents a nonzero mass vector whose line
approximates the eigenspace at rank k in operator norm. -/
def Approximates (F : Family n) (T : RatTriangle) (i : Fin n) (k : SpectralIndex) (δ : ℚ) : Prop :=
  let S := SpecGeo.eigenspace T.frame.dom k
  Module.finrank ℝ S = 1 ∧ ∃ x : EuclideanL2 T.frame.dom, x ≠ 0 ∧
    (⇑x =ᵐ[T.frame.dom.measure] eval (F.field i) ∘ T.toTriangle.symm) ∧
    ‖(Submodule.span ℝ {x}).starProjection - S.starProjection‖ ≤ (δ : ℝ)

private theorem residual_le {x g : EuclideanL2 T.frame.dom} (h : F.Valid T)
    (i : Fin n) (hx : ⇑x =ᵐ[T.frame.dom.measure] eval (F.field i) ∘ T.toTriangle.symm)
    (hg : ⇑g =ᵐ[T.frame.dom.measure] eval (F.load i) ∘ T.toTriangle.symm)
    {ρ r : ℚ} (hm : 0 < (F.table i i).mass) (hr : 0 ≤ r)
    (ht : (F.table i i).test ρ ρ ≤ r^2 * (F.table i i).mass) :
    x ≠ 0 ∧ ‖g - (ρ:ℝ) • x‖ ≤ (r:ℝ) * ‖x‖ := by
  rw [← h.integrals i i le_rfl] at hm ht
  have hp : (0:ℝ) < scale F.d := by unfold scale; positivity
  have hj := SpecGeo.Pullback.jac_pos T.toTriangle.symm
  have h₁ := T.scaled_inner (h.degrees i).1 (h.degrees i).1 hx hx
  have h₂ := T.scaled_inner (h.degrees i).2 (h.degrees i).1 hg hx
  have h₃ := T.scaled_inner (h.degrees i).2 (h.degrees i).2 hg hg
  constructor
  · have hpos : 0 < inner ℝ x x := pos_of_mul_pos_right (h₁.symm ▸
      mul_pos hj (by exact_mod_cast hm : (0:ℝ) < (gram F.d (F.field i) (F.field i) : ℝ))) hp.le
    exact fun he => (by simp [he] at hpos)
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by exact_mod_cast hr) (norm_nonneg _))).mp
    apply le_of_mul_le_mul_left _ hp
    have hcast : ((moments F.d (F.field i) (F.load i)).test ρ ρ : ℝ) ≤
        (r:ℝ)^2 * gram F.d (F.field i) (F.field i) := by
      exact_mod_cast (show (moments F.d (F.field i) (F.load i)).test ρ ρ ≤
        r^2 * gram F.d (F.field i) (F.field i) from ht)
    have hu := mul_le_mul_of_nonneg_left hcast hj.le
    rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm g x,Moments.test,moments] at hu ⊢
    push_cast at hu
    linear_combination h₃ - (ρ+ρ:ℝ) * h₂ + ((ρ:ℝ)^2 - (r:ℝ)^2) * h₁ + hu

/-- The same diagonal moments used in the inertia tests control the
projection error. Here the target is the (k+1)-st eigenvalue. -/
theorem certify_line (h : F.Valid T) (i : Fin n) (k : ℕ) (a b ρ δ : ℚ)
    (hp : ∀ h : 0 < k, T.frame.triangle.eigenvalue ⟨k,h⟩ ≤ (a:ℝ))
    (hk : T.frame.triangle.eigenvalue ⟨k+1,by omega⟩ ∈ Ioc (a:ℝ) (b:ℝ))
    (hn : (b:ℝ) < T.frame.triangle.eigenvalue ⟨k+2,by omega⟩)
    (ht : 0 < (F.table i i).mass ∧ a < ρ ∧ ρ < b ∧ 0 ≤ δ ∧
      (F.table i i).test ρ ρ ≤ (δ * min (ρ-a) (b-ρ))^2 * (F.table i i).mass) :
    F.Approximates T i ⟨k+1,by omega⟩ δ := by
  obtain ⟨u,g,he,hx,hg⟩ := T.poly_solution h.operator (F.q i)
  obtain ⟨hm,ha,hb,hd,ht⟩ := ht
  have hd' := SpecGeo.simple_window T.frame.dom k hp hk hn
  have hr := mul_nonneg hd (le_min (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb.le))
  obtain ⟨hu,hg'⟩ := residual_le h i hx hg hm hr ht
  have hspace := SpecGeo.eigenspace_eq_window T.frame.dom ⟨k+1,by omega⟩ hk hd'
  refine ⟨by rw [hspace]; exact hd', valueZero T.frame.dom u, hu, hx, ?_⟩
  have eq_proj {S R : Submodule ℝ (EuclideanL2 T.frame.dom)}
      [FiniteDimensional ℝ S] [FiniteDimensional ℝ R] (e : S = R) :
      S.starProjection = R.starProjection := by subst R; rfl
  rw [@eq_proj _ _ (SpecGeo.eigenspace_finite _ _) (Cluster.window_finite _ _ _) hspace]
  push_cast at hg'
  exact Cluster.line_projection_error (SpecGeo.compactProblem T.frame.dom)
    (ρ := (ρ:ℝ)) (x := u) (g := g) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hd) hd' hu he hg'

end Family
end ShapeAnalysis.FEM.Reference.Poly
