import ShapeAnalysis.Variation.Compression

/-! The inverse affine chart. The reference mass is fixed and the energy is quadratic. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

namespace Motion
variable (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex)
  {s t : ℝ}

private def step (h : |t| * ‖A‖ < 1) : Euc d ≃ᴬ[ℝ] Euc d :=
  let L := ContinuousLinearMap.id ℝ (Euc d) + t • A
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x + (t • A) x = 0 at hx
    by_contra hn
    have ha : ‖t • A‖ < 1 := by rwa [norm_smul,Real.norm_eq_abs]
    exact ((t • A).le_opNorm x |>.trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ha)).ne
        (by rw [eq_neg_of_add_eq_zero_right hx,norm_neg])
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv.toContinuousAffineEquiv

private def preDomain (e : Euc d ≃ᴬ[ℝ] Euc d) : EuclideanDomain d where
  positive_dim := Ω.positive_dim
  carrier := ⟨e ⁻¹' (Ω.carrier : Set (Euc d)),Ω.carrier.isOpen.preimage e.continuous⟩
  nonempty_carrier := by
    obtain ⟨x,hx⟩ := Ω.nonempty_carrier
    exact ⟨e.symm x,show e (e.symm x) ∈ Ω.carrier by simpa⟩
  isBounded_carrier := (Ω.isBounded_carrier.isCompact_closure.image
    e.symm.continuous).isBounded.subset fun x hx => ⟨e x,subset_closure hx,e.symm_apply_apply x⟩

/-- The inverse image of Ω by x ↦ x + t A x in the chart. -/
def domain (t : ℝ) : EuclideanDomain d :=
  if h : |t| * ‖A‖ < 1 then preDomain Ω (step A h) else Ω

theorem mem_domain (h : |t| * ‖A‖ < 1) (x : Euc d) :
    x ∈ (domain Ω A t).carrier ↔ x + t • A x ∈ Ω.carrier := by
  rw [domain,dif_pos h]
  rfl

def eigen (t : ℝ) := level (domain Ω A t) k

@[simp] theorem eigen_zero : eigen Ω A k 0 = level Ω k := by
  have he : domain Ω A 0 = Ω := by
    have hc : (domain Ω A 0).carrier = Ω.carrier := by
      ext x
      simp [mem_domain Ω A (t := 0) (by simp)]
    generalize domain Ω A 0 = U at *
    cases Ω; cases U; congr
  rw [eigen,he]

def transform (t : ℝ) : EuclideanGradL2 Ω →L[ℝ] EuclideanGradL2 Ω :=
  ContinuousLinearMap.id ℝ _ + t • action Ω A

theorem scaled (h : |t| * ‖A‖ < 1) :
    ∃ (T : zeroGraph Ω ≃ₗ[ℝ] zeroGraph (domain Ω A t)) (c : ℝ), 0 < c ∧ ∀ x,
      ‖valueZero (domain Ω A t) (T x)‖^2 = c * ‖valueZero Ω x‖^2 ∧
      ‖gradZero (domain Ω A t) (T x)‖^2 = c * ‖transform Ω A t (gradZero Ω x)‖^2 := by
  let e := step A h
  have hs : e ⁻¹' (Ω.carrier : Set (Euc d)) = (domain Ω A t).carrier := by
    rw [domain,dif_pos h]; rfl
  obtain ⟨T,hT⟩ := transport_scaled e hs
  refine ⟨T,jac e,jac_pos e,fun x => ?_⟩
  have he : action Ω (linear e) = transform Ω A t := by
    rw [show linear e = ContinuousLinearMap.id ℝ _ + t • A from rfl,action_add,action_smul]
    ext1 v
    simp [transform,action_id]
  rw [← he]
  exact hT x

theorem transfer (h : |t| * ‖A‖ < 1) :
    ∃ T : zeroGraph Ω ≃ₗ[ℝ] zeroGraph (domain Ω A t), ∀ x,
      variationalRayleighQuotient (problem (domain Ω A t)) (T x) =
        quotientAt (transform Ω A t) x := by
  obtain ⟨T,c,hc,ht⟩ := scaled Ω A h
  refine ⟨T,fun x => ?_⟩
  rw [quotient,(ht x).1,(ht x).2,mul_div_mul_left _ _ hc.ne']
  rfl

theorem action_le (g : EuclideanGradL2 Ω) : ‖action Ω A g‖ ≤ ‖A‖*‖g‖ :=
  ((action Ω A).le_opNorm g).trans (mul_le_mul_of_nonneg_right (action_bound Ω A) (norm_nonneg _))

theorem change (h : |t| *‖A‖ ≤ 1) : EnergyChange (transform Ω A t) (3*(|t| *‖A‖)) := by
  let B := t • action Ω A
  have hb (g) : ‖B g‖ ≤ |t| *‖A‖*‖g‖ := by
    rw [show B g = t • action Ω A g from rfl,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (action_le Ω A g) (abs_nonneg t)
  intro x y
  have hy : ‖y + B y‖ ≤ 2*‖y‖ := by
    linarith only [norm_add_le y (B y),hb y,mul_le_mul_of_nonneg_right h (norm_nonneg y)]
  change |inner ℝ (x+B x) (y+B y) - inner ℝ x y| ≤ _
  rw [inner_add_left,inner_add_right,add_right_comm,add_assoc,add_sub_cancel_left]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hb x) hy (norm_nonneg _) (by positivity)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)))).trans_eq
      (by ring))

private theorem compare (hs : |s| * ‖A‖ < 1/2) (ht : |t| * ‖A‖ < 1/2) :
    eigen Ω A k t ≤ (1+2*|t-s| * ‖A‖)^2 * eigen Ω A k s := by
  obtain ⟨S,hS⟩ := transfer Ω A (show |s| * ‖A‖ < 1 by linarith)
  obtain ⟨T,hT⟩ := transfer Ω A (show |t| * ‖A‖ < 1 by linarith)
  obtain ⟨L,hL⟩ := attained (domain Ω A s) k
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  let U := S.symm.trans T
  refine upper_of_injection _ (U.toLinearMap.comp L.carrier.subtype)
    (U.injective.comp L.carrier.subtype_injective)
    (by rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin]; rfl) ?_
  intro x hx
  let y := S.symm x.val
  let g := gradZero Ω y
  have h₁ : ‖g‖ ≤ 2*‖transform Ω A s g‖ := by
    have h := norm_le_norm_sub_add g (transform Ω A s g)
    rw [show g-transform Ω A s g = -(s • action Ω A g) by
      simp [transform], norm_neg,norm_smul,Real.norm_eq_abs] at h
    linarith only [h,mul_le_mul_of_nonneg_left (action_le Ω A g) (abs_nonneg s),
      mul_le_mul_of_nonneg_right hs.le (norm_nonneg g)]
  have h₂ : ‖transform Ω A t g‖ ≤ (1+2*|t-s| * ‖A‖)*‖transform Ω A s g‖ := by
    have h := norm_le_norm_sub_add (transform Ω A t g) (transform Ω A s g)
    rw [show transform Ω A t g - transform Ω A s g = (t-s) • action Ω A g by
      simp [transform,sub_smul],norm_smul,Real.norm_eq_abs] at h
    linarith only [h,mul_le_mul_of_nonneg_left (action_le Ω A g) (abs_nonneg (t-s)),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ |t-s| * ‖A‖ by positivity)]
  have hq : quotientAt (transform Ω A s) y ≤ eigen Ω A k s := by
    rw [← hS, show S y = x.val from S.apply_symm_apply _]
    exact hL x hx
  change variationalRayleighQuotient _ (T y) ≤ _
  rw [hT]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
  unfold quotientAt
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₂ _) (sq_nonneg _)

theorem continuous (hs : |s| * ‖A‖ < 1/2) : ContinuousAt (eigen Ω A k) s := by
  let c (t : ℝ) := (1+2*|t-s| * ‖A‖)^2
  have hc : Continuous c := by unfold c; fun_prop
  have hp : ∀ t, 0 < c t := by intro t; unfold c; positivity
  have he : c s = 1 := by simp [c]
  have small : ∀ᶠ t in 𝓝 s, |t| * ‖A‖ < 1/2 :=
    (show Continuous (fun t : ℝ => |t| * ‖A‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hs)
  have hl : Tendsto (fun t => eigen Ω A k s / c t) (𝓝 s) (𝓝 (eigen Ω A k s)) := by
    simpa only [he,div_one] using! (tendsto_const_nhds (x := eigen Ω A k s)).div
      (hc.tendsto s) (hp s).ne'
  have hu : Tendsto (fun t => c t * eigen Ω A k s) (𝓝 s) (𝓝 (eigen Ω A k s)) := by
    simpa only [he,one_mul] using (hc.tendsto s).mul (tendsto_const_nhds (x := eigen Ω A k s))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ (small.mono fun t h => compare Ω A k hs h)
  filter_upwards [small] with t ht
  rw [div_le_iff₀ (hp t),mul_comm]
  simpa [c,abs_sub_comm s t] using compare Ω A k ht hs

theorem small : ∀ᶠ t : ℝ in 𝓝 0, |t| * ‖A‖ < 1/2 :=
  (show Continuous (fun t : ℝ => |t| * ‖A‖) by fun_prop).continuousAt.eventually
    (gt_mem_nhds (by norm_num))

end Motion
end ShapeAnalysis.SpecGeo
