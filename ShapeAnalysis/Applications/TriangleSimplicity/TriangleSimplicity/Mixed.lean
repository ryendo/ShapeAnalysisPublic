import TriangleSimplicity.Remaining

/-! A lower certificate in local flux coordinates. No inverse mass matrix
or explicit linear right inverse of divergence enters the certificate. -/
noncomputable section
namespace TriangleSimplicity.Certificates
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.Verified
open SpectralGeometry SpectralGeometry.Sobolev Intval2Lean Matrix

private theorem match_load {m n k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (p : X →ₗ[ℝ] (Fin m → ℝ))
    (d : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (C : Reals n n)
    (hk : Indexed.negIndex C + k ≤ n) (hd : m < Module.finrank ℝ X + k)
    (hn : ∀ z, d z = 0 → 0 ≤ z ⬝ᵥ C.mulVec z → z = 0) :
    ∃ x z, x ≠ 0 ∧ p x = d z ∧ 0 ≤ z ⬝ᵥ C.mulVec z := by
  obtain ⟨f,hf,he⟩ := trial_of_inertia C hk
  let g := p.coprod (-(d.comp f))
  have h : ¬ Function.Injective g := by
    intro hi
    have e := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_fin,Fintype.card_fin] at e
    exact hd.not_ge e
  obtain ⟨u,v,e,hne⟩ := Function.not_injective_iff.mp h
  let w := u-v
  have hg : g w = 0 := by rw [show w = u-v from rfl,map_sub,e,sub_self]
  change p w.1 + -d (f w.2) = 0 at hg
  rw [← sub_eq_add_neg,sub_eq_zero] at hg
  refine ⟨w.1,f w.2,?_,hg,he _⟩
  intro hx
  have hw := hn (f w.2) (hg.symm.trans (by rw [hx,map_zero])) (he _)
  have ht : w.2 = 0 := hf (hw.trans (map_zero f).symm)
  exact (sub_ne_zero.mpr hne) (Prod.ext hx ht : w = 0)

structure Mixed (T : Triangle) (l : ℝ) where
  m : ℕ
  n : ℕ
  S : FEM.Cells (domain T) m
  h : ℝ
  c : ℝ
  width : S.Width h
  nonneg : 0 ≤ c
  pos : 0 < h^2+c
  loss : l * (h^2+c) ≤ 1
  flux : (Fin n → ℝ) →ₗ[ℝ] EuclideanGradL2 (domain T)
  load : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)
  balance (z w) : inner ℝ (flux z) (gradZero (domain T) w) =
    inner ℝ (S.load (load z)) (valueZero (domain T) w)
  F : LDL n
  /-- Exclude common null vectors only where the certified form is nonnegative. -/
  kernel (z) : load z = 0 → flux z = 0 →
    0 ≤ z ⬝ᵥ (Matrix.of fun i j => (F.entry i j : ℝ)).mulVec z → z = 0
  lower (z) : z ⬝ᵥ (Matrix.of fun i j => (F.entry i j : ℝ)).mulVec z ≤
    c * ‖S.load (load z)‖^2 - ‖flux z‖^2
  count : F.count + (m-2) ≤ n

theorem Mixed.sound {T l} (A : Mixed T l) : l ≤ eigenvalue T 3 := by
  refine ((le_div_iff₀ A.pos).mpr A.loss).trans ?_
  obtain ⟨p,hp⟩ := A.S.projection A.width
  apply SpecGeo.lower_of_trials
  intro L
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  let C : Reals A.n A.n := Matrix.of fun i j => (A.F.entry i j : ℝ)
  have hC : Indexed.negIndex C + (A.m-2) ≤ A.n := by
    rw [A.F.inertia C (fun _ _ => rfl)]
    exact A.count
  have hd : A.m < Module.finrank ℝ L.carrier + (A.m-2) := by
    rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin]
    change A.m < 3+(A.m-2)
    omega
  have hz (z) (h : A.load z = 0) (g : 0 ≤ z ⬝ᵥ C.mulVec z) : z = 0 := by
    have hb := g.trans (A.lower z)
    rw [h,map_zero,norm_zero] at hb
    refine A.kernel _ h ?_ g
    apply norm_eq_zero.mp
    nlinarith only [hb]
  obtain ⟨u,z,hu,he,hf⟩ := match_load (p.comp L.carrier.subtype) A.load C hC hd hz
  refine ⟨u,hu,?_⟩
  have hg := sub_nonneg.mp (hf.trans (A.lower z))
  change p u = A.load z at he
  obtain ⟨hi,hs⟩ := hp u
  rw [he] at hi hs
  have hb : ‖A.S.load (A.load z)‖^2 ≤ A.c * ‖gradZero (domain T) u‖^2 := by
    by_cases he' : A.S.load (A.load z) = 0
    · rw [he',norm_zero,zero_pow (by decide)]
      exact mul_nonneg A.nonneg (sq_nonneg _)
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (A.flux z) (gradZero (domain T) u))
    rw [A.balance,hi] at hcs
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he'))
    calc
      _ ≤ (‖A.flux z‖ * ‖gradZero (domain T) u‖)^2 := by
        rw [← sq]; exact pow_le_pow_left₀ (sq_nonneg _) hcs 2
      _ ≤ A.c * ‖A.S.load (A.load z)‖^2 * ‖gradZero (domain T) u‖^2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
      _ = _ := by ring
  have hv : valueZero (domain T) u ≠ 0 := L.gamma_ne_zero u hu
  change 1 / (A.h^2+A.c) ≤ variationalRayleighQuotient (SpecGeo.problem (domain T)) u
  rw [SpecGeo.Pullback.quotient,div_le_div_iff₀ A.pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))]
  linarith only [hb,hs]

end TriangleSimplicity.Certificates
