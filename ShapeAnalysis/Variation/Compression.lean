import ShapeAnalysis.Variation.Block

/-! Compression to a full eigenspace. The rank is relative to all strictly lower levels. -/
noncomputable section
open Set Filter Topology SpectralGeometry SpectralGeometry.Sobolev
namespace ShapeAnalysis.SpecGeo
open ShapeAnalysis.SpecGeo.Pullback
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {d : ℕ} {Ω D : EuclideanDomain d} {k : SpectralIndex}
  {a b κ ε : ℝ}

/-- A test space of sufficient dimension inside the unperturbed eigenspace. -/
structure TestPlane (Ω : EuclideanDomain d) (k : SpectralIndex) where
  space : Submodule ℝ (zeroGraph Ω)
  inside : space ≤ modes Ω k
  size : k.val ≤ (compactProblem Ω).countLT (level Ω k) + Module.finrank ℝ space

instance (S : TestPlane Ω k) : FiniteDimensional ℝ S.space :=
  let _ : FiniteDimensional ℝ (modes Ω k) := (compactProblem Ω).solution_finite _
  Submodule.finiteDimensional_of_le S.inside

theorem TestPlane.vector (S : TestPlane Ω k) : ∃ x ∈ S.space, x ≠ (0 : zeroGraph Ω) := by
  have h : (compactProblem Ω).countLT (level Ω k) < k.val :=
    (((compactProblem Ω).level_eq_iff ⟨k,valid Ω k⟩ _).mp rfl).1
  apply (Submodule.ne_bot_iff _).mp
  intro he
  have hs := S.size
  rw [he,finrank_bot,add_zero] at hs
  exact h.not_ge hs

variable {F : EuclideanGradL2 Ω →L[ℝ] EuclideanGradL2 Ω}

def quotientAt (F : EuclideanGradL2 Ω →L[ℝ] EuclideanGradL2 Ω) (x : zeroGraph Ω) :=
  ‖F (gradZero Ω x)‖^2 / ‖valueZero Ω x‖^2

theorem EnergyChange.diagonal (h : EnergyChange F ε) (g) :
    |‖F g‖^2 - ‖g‖^2| ≤ ε * ‖g‖^2 := by
  simpa only [real_inner_self_eq_norm_sq,mul_assoc,sq] using h g g

theorem EnergyChange.mode (h : EnergyChange F ε) {x : zeroGraph Ω}
    (hx : x ∈ modes Ω k) (hn : x ≠ 0) :
    (1-ε)*level Ω k ≤ quotientAt F x ∧ quotientAt F x ≤ (1+ε)*level Ω k := by
  have hc := abs_le.mp (h.diagonal (gradZero Ω x))
  rw [mode_energy hx] at hc
  rw [quotientAt, le_div_iff₀ (mass_pos hn), div_le_iff₀ (mass_pos hn)]
  constructor <;> linarith only [hc.1,hc.2]

variable (gap : BlockGap Ω k a b κ) (h : EnergyChange F ε) (he : 2*ε ≤ κ)
  (T : zeroGraph Ω ≃ₗ[ℝ] zeroGraph D)
  (ht : ∀ x, variationalRayleighQuotient (problem D) (T x) = quotientAt F x)
include gap h he

private theorem deviation_ratio {x w : zeroGraph Ω} (hx : x ∈ modes Ω k) (hn : x ≠ 0)
    (ho : inner ℝ (valueZero Ω x) (valueZero Ω w) = 0) :
    |‖F (gradZero Ω (x+w))‖^2 - quotientAt F x * ‖valueZero Ω (x+w)‖^2 -
      (‖gradZero Ω w‖^2 - level Ω k * ‖valueZero Ω w‖^2)| ≤
      κ * (‖gradZero Ω w‖^2 + level Ω k * ‖valueZero Ω w‖^2) +
        (2*level Ω k*ε^2/κ)*‖valueZero Ω (x+w)‖^2 := by
  have hg : inner ℝ (gradZero Ω x) (gradZero Ω w) = 0 := by
    change (problem Ω).a x w = _
    rw [show (problem Ω).a x w = level Ω k * inner ℝ (valueZero Ω x) (valueZero Ω w) from hx w,
      ho,mul_zero]
  have hd := h.deviation gap.pos he hg 1 (‖valueZero Ω w‖/‖valueZero Ω x‖)
  have hp := (sq_pos_iff.mp (mass_pos hn))
  have hk := gap.pos
  have hm : ‖valueZero Ω (x+w)‖^2 = ‖valueZero Ω x‖^2 + ‖valueZero Ω w‖^2 := by
    rw [map_add,norm_add_sq_real,ho]; ring
  rw [one_smul,one_pow,div_pow,mode_energy hx,
    show level Ω k * ‖valueZero Ω x‖^2 * (‖valueZero Ω w‖^2 / ‖valueZero Ω x‖^2) =
      level Ω k * ‖valueZero Ω w‖^2 by field_simp] at hd
  rw [hm, map_add,quotientAt]
  convert hd using 2 <;> field_simp [hp]

omit h he in
private theorem low_case {w : zeroGraph Ω}
    (hw : w ∈ (compactProblem Ω).spectralBand (Iic a)) :
    (1+κ)*‖gradZero Ω w‖^2 ≤ (1-κ)*level Ω k*‖valueZero Ω w‖^2 := by
  have hs : ‖gradZero Ω w‖^2 ≤ a*‖valueZero Ω w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (compactProblem Ω).band_bound (s := Iic a) (fun _ t => t) hw
  have hk := gap.pos
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+κ)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right gap.low (sq_nonneg _))

include ht

/-- A trial plane on the block yields an upper bound at the corresponding full rank. -/
theorem BlockGap.compression_upper (S : TestPlane Ω k) {r : ℝ}
    (hr : ∀ x ∈ S.space, x ≠ (0 : zeroGraph Ω) → quotientAt F x ≤ r) :
    level D k ≤ r + 2*level Ω k*ε^2/κ := by
  let P := compactProblem Ω
  let W := P.spectralBand (Iic a)
  let _ : FiniteDimensional ℝ W := P.band_finite_le a
  have hz : S.space ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have ho := gap.orth (S.inside hx.1) hx.2
    rw [real_inner_self_eq_norm_sq] at ho
    exact Classical.byContradiction fun hn => (mass_pos hn).ne' ho
  let U := S.space ⊔ W
  let _ : FiniteDimensional ℝ U := inferInstanceAs (FiniteDimensional ℝ (S.space ⊔ W : Submodule ℝ (zeroGraph Ω)))
  have hd : k.val ≤ Module.finrank ℝ U := by
    have ht' := S.space.finrank_sup_add_finrank_inf_eq W
    rw [hz,finrank_bot,add_zero,add_comm] at ht'
    have hs := S.size
    rw [← gap.count] at hs
    exact hs.trans_eq ht'.symm
  let j : SpectralIndex := ⟨_,k.property.trans_le hd⟩
  apply (level_mono D (show k ≤ j from hd)).trans
  refine upper_of_injection (E := ↥U) D (T.toLinearMap.comp U.subtype)
    (T.injective.comp U.subtype_injective) rfl ?_
  intro y hn
  have hp := mass_pos (x := y.val) (fun e => hn (Subtype.ext e))
  change variationalRayleighQuotient (problem D) (T y.val) ≤ _
  rw [ht,quotientAt,div_le_iff₀ hp]
  obtain ⟨x,hx',w,hw,hxw⟩ := Submodule.mem_sup.mp y.property
  rw [← hxw]
  have hl := low_case gap hw
  by_cases hx : x = 0
  · obtain ⟨z,hz,hzn⟩ := S.vector
    have hr' := ((h.mode (S.inside hz) hzn).1.trans (hr z hz hzn))
    have hk := gap.pos
    have hp' := level_pos Ω k
    have hs : (1-κ)*level Ω k ≤ r + 2*level Ω k*ε^2/κ := by
      linarith only [hr',mul_le_mul_of_nonneg_right (show ε ≤ κ by linarith) hp'.le,
        show 0 ≤ 2*level Ω k*ε^2/κ by positivity]
    rw [hx,zero_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    linarith only [hl,(abs_le.mp (h.diagonal (gradZero Ω w))).2,
      mul_le_mul_of_nonneg_right (show ε ≤ κ by linarith) (sq_nonneg ‖gradZero Ω w‖)]
  · have hm := S.inside hx'
    have hd' := (abs_le.mp (deviation_ratio gap h he hm hx (gap.orth hm hw))).2
    linarith only [hl,hd',mul_le_mul_of_nonneg_right (hr x hx' hx)
      (sq_nonneg ‖valueZero Ω (x+w)‖)]

omit gap he in
theorem EnergyChange.level_upper (hp : 0 ≤ ε) (k : SpectralIndex) :
    level D k ≤ (1+ε)*level Ω k := by
  obtain ⟨L,hL⟩ := attained Ω k
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  refine upper_of_injection D (T.toLinearMap.comp L.carrier.subtype)
    (T.injective.comp L.carrier.subtype_injective)
    (by rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin]; rfl) ?_
  intro x hx
  have hs := hL x hx
  have hm := mass_pos (x := x.val) (fun e => hx (Subtype.ext e))
  rw [quotient,div_le_iff₀ hm] at hs
  change variationalRayleighQuotient (problem D) (T x.val) ≤ _
  rw [ht,quotientAt,div_le_iff₀ hm]
  linarith only [(abs_le.mp (h.diagonal (gradZero Ω x.val))).2,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+ε by positivity)]

private theorem project_ne (hp : 0 ≤ ε) {x : zeroGraph Ω} (hn : x ≠ 0)
    (hs : quotientAt F x ≤ level D k) :
    truncateBand Ω (level Ω k) x ≠ 0 := by
  intro heq
  have ho := (truncateBand_spec Ω (level Ω k) x).2
  rw [heq,sub_zero] at ho
  have hi := mul_le_mul_of_nonneg_left (gap.above x ho) (sub_nonneg.mpr gap.small)
  have hm := mass_pos hn
  have hu := hs.trans (h.level_upper T ht hp k)
  rw [quotientAt,div_le_iff₀ hm] at hu
  have hk : ε < κ := by linarith [gap.pos]
  linarith only [hu,hi,(abs_le.mp (h.diagonal (gradZero Ω x))).1,
    mul_le_mul_of_nonneg_right gap.high hm.le,
    mul_lt_mul_of_pos_right hk (mul_pos (level_pos Ω k) hm),
    mul_le_mul_of_nonneg_right hk.le (sq_nonneg ‖gradZero Ω x‖)]

omit ht in
private theorem project_ratio {x : zeroGraph Ω}
    (hx : valueZero Ω x ∈ ((compactProblem Ω).massBand a)ᗮ)
    (hn : truncateBand Ω (level Ω k) x ≠ 0) :
    quotientAt F (truncateBand Ω (level Ω k) x) ≤
      quotientAt F x + 2*level Ω k*ε^2/κ := by
  let z := truncateBand Ω (level Ω k) x
  have hp := mass_pos (x := x) (fun e => hn (by rw [e,map_zero]))
  have hz := truncateBand_spec Ω (level Ω k) x
  have hm := gap.high_mode hx hz.1 hz.2
  have ho : inner ℝ (valueZero Ω z) (valueZero Ω (x-z)) = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz.2 _ ⟨z,hz.1,rfl⟩
  have hd := (abs_le.mp (deviation_ratio gap h he hm hn ho)).1
  change quotientAt F z ≤ _
  have hq : quotientAt F x * ‖valueZero Ω x‖^2 = ‖F (gradZero Ω x)‖^2 :=
    div_mul_cancel₀ _ hp.ne'
  rw [show truncateBand Ω (level Ω k) x = z from rfl, add_sub_cancel] at hd
  apply le_of_mul_le_mul_right _ hp
  have hl := mul_le_mul_of_nonneg_left (gap.above _ hz.2) (sub_nonneg.mpr gap.small)
  linarith only [hq,hd,hl,
    mul_le_mul_of_nonneg_right gap.high (sq_nonneg ‖valueZero Ω (x-z)‖)]

/-- Conversely the projection of an attained trial space, after killing the
lower modes, supplies a test plane of the required relative rank. -/
theorem BlockGap.compression_lower (hp : 0 ≤ ε) :
    ∃ S : TestPlane Ω k, ∀ x ∈ S.space, x ≠ (0 : zeroGraph Ω) →
      quotientAt F x ≤ level D k + 2*level Ω k*ε^2/κ := by
  let P := compactProblem Ω
  let _ := P.massBand_finite a
  obtain ⟨L,hL⟩ := attained D k
  let _ : FiniteDimensional ℝ L.carrier := Module.Finite.of_basis L.basis
  let f := T.symm.toLinearMap.comp L.carrier.subtype
  let g := (P.massBand a).orthogonalProjectionOnto.toLinearMap.comp
    ((valueZero Ω).toLinearMap.comp f)
  let K := LinearMap.ker g
  let Z := (truncateBand Ω (level Ω k)).comp (f.comp K.subtype)
  have ho (x : K) : valueZero Ω (f x.val) ∈ (P.massBand a)ᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp x.property
  have hf (x : K) (hx : x ≠ 0) : f x.val ≠ 0 :=
    (map_ne_zero_iff f (T.symm.injective.comp L.carrier.subtype_injective)).mpr
      (fun e => hx (Subtype.ext e))
  have hq (x : K) (hx : x ≠ 0) : quotientAt F (f x.val) ≤ level D k := by
    rw [← ht,show T (f x.val) = x.val.val from T.apply_symm_apply _]
    exact hL x.val (fun e => hx (Subtype.ext e))
  have hi : Function.Injective Z := by
    apply (injective_iff_map_eq_zero Z).mpr
    intro x heq
    exact Classical.byContradiction fun hn =>
      project_ne gap h he T ht hp (hf x hn) (hq x hn) heq
  refine ⟨⟨LinearMap.range Z,?_,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    have hz := truncateBand_spec Ω (level Ω k) (f x.val)
    exact gap.high_mode (ho x) hz.1 hz.2
  · rw [LinearMap.finrank_range_of_inj hi,← gap.count]
    have hd := g.finrank_range_add_finrank_ker
    rw [Module.finrank_eq_card_basis L.basis,Fintype.card_fin] at hd
    have hm := (LinearMap.range g).finrank_le
    rw [Cluster.mass_dimension] at hm
    exact hd.ge.trans (Nat.add_le_add_right hm _)
  · rintro _ ⟨x,rfl⟩ hn
    have hx := (map_ne_zero_iff Z hi).mp hn
    exact (project_ratio gap h he (ho x) hn).trans (add_le_add_left (hq x hx) _)

end ShapeAnalysis.SpecGeo
