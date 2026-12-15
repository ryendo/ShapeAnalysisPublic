import ShapeAnalysis.Numerics.FEM.PolynomialLoad
import ShapeAnalysis.Spectrum.Temple

/-! Two rational sign tests enclose a continuous Dirichlet eigenvalue. -/
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.FEM
namespace Reference.Poly

/-- All three integrals have the same positive common factor. -/
structure Moments where
  mass : ℤ
  energy : ℤ
  squareLoad : ℤ
  deriving DecidableEq

def moments (d : ℕ) (p g : Terms) : Moments :=
  ⟨gram d p p,gram d g p,gram d g g⟩

/-- Split an expensive integer contraction into independently checked row blocks. -/
theorem gram_split (d k : ℕ) (p q : Terms) :
    gram d p q = gram d (p.take k) q + gram d (p.drop k) q := by
  induction p generalizing k with
  | nil => simp [gram]
  | cons m p ih =>
    cases k with
    | zero => simp [gram]
    | succ k =>
      have h := ih k
      simp only [gram,List.foldr_cons,List.take_succ_cons,List.drop_succ_cons] at h ⊢
      rw [h,add_assoc]

theorem moments_eq {d : ℕ} {p g : Terms} {M : Moments}
    (hm : gram d p p = M.mass) (he : gram d g p = M.energy)
    (hl : gram d g g = M.squareLoad) : moments d p g = M := by
  rw [moments,hm,he,hl]

def Moments.test (M : Moments) (a b : ℚ) :=
  (M.squareLoad : ℚ) - (a+b)*M.energy + a*b*M.mass

end Reference.Poly
namespace RatTriangle
open Reference Reference.Poly
variable (T : RatTriangle) {d : ℕ} {p q : Terms}

theorem scaled_inner {x y : EuclideanL2 T.frame.dom}
    (hp : fits d p) (hq : fits d q)
    (hx : ⇑x =ᵐ[T.frame.dom.measure] eval p ∘ T.toTriangle.symm)
    (hy : ⇑y =ᵐ[T.frame.dom.measure] eval q ∘ T.toTriangle.symm) :
    (scale d : ℝ) * inner ℝ x y =
      SpecGeo.Pullback.jac T.toTriangle.symm * (gram d p q : ℝ) := by
  have he : inner ℝ x y = ∫ z, eval p (T.toTriangle.symm z) * eval q (T.toTriangle.symm z)
      ∂T.frame.dom.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx,hy] with z h₁ h₂
    rw [h₁,h₂,Real.inner_apply]
    rfl
  rw [he,Chart.integral_comp _ T.preimage_domain (fun z => eval p z * eval q z),gram_eq hp hq]
  ring

private theorem sign {x y : EuclideanL2 T.frame.dom} {a b : ℚ}
    (hp : fits d p) (hq : fits d q)
    (hx : ⇑x =ᵐ[T.frame.dom.measure] eval p ∘ T.toTriangle.symm)
    (hy : ⇑y =ᵐ[T.frame.dom.measure] eval q ∘ T.toTriangle.symm)
    (h : (moments d p q).test a b < 0) :
    inner ℝ (y - (a:ℝ) • x) (y - (b:ℝ) • x) < 0 := by
  have hpos : (0:ℝ) < scale d := by unfold scale; positivity
  have hm := T.scaled_inner hp hp hx hx
  have he := T.scaled_inner hq hp hy hx
  have hl := T.scaled_inner hq hq hy hy
  have ht : ((moments d p q).test a b : ℝ) < 0 := by exact_mod_cast h
  apply neg_of_mul_neg_right _ hpos.le
  refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg (SpecGeo.Pullback.jac_pos T.toTriangle.symm) ht)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm y x,Moments.test,moments]
  push_cast
  linear_combination hl - ((a:ℝ)+b) * he + (a:ℝ)*b * hm

/-- The polynomial and integer coefficients are untrusted witnesses. The
neighbor estimates refer to the original continuous Dirichlet spectrum. -/
theorem temple (k : ℕ) (A : Operator) (d : ℕ) (r : Terms) (M : Moments) (a b l u : ℚ)
    (hp : ∀ hk : 0 < k, Triangle.eigenvalue T.frame.triangle ⟨k,hk⟩ ≤ (a:ℝ))
    (hn : (b:ℝ) ≤ Triangle.eigenvalue T.frame.triangle ⟨k+2,by omega⟩)
    (ha : A.valid T)
    (hf : fits d (shift 0 0 A.s (trial r)) ∧ fits d (A.load (trial r)))
    (hm : moments d (shift 0 0 A.s (trial r)) (A.load (trial r)) = M)
    (hs : l < b ∧ a < u ∧ M.test l b < 0 ∧ M.test a u < 0) :
    Triangle.eigenvalue T.frame.triangle ⟨k+1,by omega⟩ ∈ Ioo (l:ℝ) (u:ℝ) := by
  obtain ⟨x,y,he,hx,hy⟩ := T.poly_solution ha r
  subst M
  exact SpecGeo.temple T.frame.dom hp hn (by exact_mod_cast hs.1) (by exact_mod_cast hs.2.1)
    he (T.sign hf.1 hf.2 hx hy hs.2.2.1) (T.sign hf.1 hf.2 hx hy hs.2.2.2)

end RatTriangle
end ShapeAnalysis.FEM
