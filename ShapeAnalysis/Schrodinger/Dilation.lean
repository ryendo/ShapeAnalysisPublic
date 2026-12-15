import ShapeAnalysis.Schrodinger.Molecule
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Joint dilation of a ten-electron wave function and the nuclear
coordinates. The space of admissible normalized states is invariant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Dilation

def stretch (c : ℝ) (u : Space → ℝ) (x : Space) := c^15 * u (c • x)
def state (c : ℝ) (u : Wave 10) (x : Config 10) := c^15 * u (c • x)

variable {c : ℝ} (hc : 0 < c) {v : Space → ℝ}
include hc

private theorem radial_change {f : ℝ → ℝ} (a : ℝ)
    (h : IntegrableOn (deriv f) (Ioi 0)) (ht : Tendsto f atTop (𝓝 0)) :
    IntegrableOn (deriv (fun r => a * f (c*r))) (Ioi 0) ∧
    Tendsto (fun r => a * f (c*r)) atTop (𝓝 0) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff (deriv f) 0 hc).mpr (by simpa using h)
  constructor
  · have he : deriv (fun r => a * f (c*r)) = fun r => a * (c * deriv f (c*r)) := by
      funext r
      rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul]
    rw [he]
    exact ((show Integrable _ _ from hi).const_mul c).const_mul a
  · simpa using (ht.comp (tendsto_id.const_mul_atTop hc)).const_mul a

theorem kinetic (h : Slice v) :
    kin (stretch c v) = fun x => c^32 * kin v (c • x) := by
  funext x
  obtain ⟨a,ha⟩ := exists_ne (c • x)
  have hv := ((h.reg a).diff _ ha.symm).hasFDerivAt
  have hd : HasFDerivAt (stretch c v) (c^15 • (c • fderiv ℝ v (c • x))) x := by
    have he : (fderiv ℝ v (c • x)).comp (c • ContinuousLinearMap.id ℝ Space) =
        c • fderiv ℝ v (c • x) := by ext z; simp
    rw [← he]
    exact (hv.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)).const_smul (c^15)
  rw [kin,hd.fderiv,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos hc,kin]
  ring

private theorem distance (x a : Space) : ‖c • x - c • a‖ = c * ‖x-a‖ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]

theorem nucleus (a : Space) :
    attraction a (stretch c v) = fun x => c^31 * attraction (c • a) v (c • x) := by
  funext x
  rw [attraction,attraction,stretch,distance hc,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  field_simp

theorem regular (h : Slice v) : Slice (stretch c v) := by
  refine ⟨fun a => ?_,?_,?_,?_⟩
  · have ha := h.reg (c • a)
    have fray (w : Direction) : flux (ray a (stretch c v) w) =
        fun r => c^28 * flux (ray (c • a) v w) (c*r) := by
      funext r
      simp only [flux,ray,stretch,smul_add,smul_smul]
      ring
    have hray (w : Direction) : hflux (ray a (stretch c v) w) =
        fun r => c^29 * hflux (ray (c • a) v w) (c*r) := by
      funext r
      simp only [hflux,ray,stretch,smul_add,smul_smul]
      ring
    refine ⟨⟨fun x hx => ?_,?_,?_,?_⟩,?_,?_,?_⟩
    · have hi : c • x ≠ c • a := fun he => hx (smul_right_injective _ hc.ne' he)
      exact ((ha.diff _ hi).comp x (f := fun y : Space => c • y) (by fun_prop)).const_mul _
    · exact (ha.cont.comp (f := fun y : Space => c • y) (by fun_prop)).const_mul _
    · intro w
      rw [fray w]
      exact (radial_change hc _ (ha.integrable w) (ha.tail w)).2
    · intro w
      rw [fray w]
      exact (radial_change hc _ (ha.integrable w) (ha.tail w)).1
    · have he : inverseSquare a (stretch c v) =
          fun x => c^32 * inverseSquare (c • a) v (c • x) := by
        funext x
        rw [inverseSquare,inverseSquare,stretch,distance hc,mul_pow c,div_eq_mul_inv,
          div_eq_mul_inv,mul_inv]
        field_simp
      rw [he]
      exact (ha.square.comp_smul hc.ne').const_mul _
    · intro w
      rw [hray w]
      exact (radial_change hc _ (ha.radial w) (ha.limit w)).1
    · intro w
      rw [hray w]
      exact (radial_change hc _ (ha.radial w) (ha.limit w)).2
  · simp only [stretch,mul_pow]
    exact (h.mass.comp_smul hc.ne').const_mul _
  · rw [kinetic hc h]
    exact (h.kinetic.comp_smul hc.ne').const_mul _
  · intro a
    rw [nucleus hc]
    exact ((h.potential _).comp_smul hc.ne').const_mul _

variable {u : Wave 10} {spin : Fin 10 → Bool}

omit hc in
theorem slice_eq (i : Fin 10) (y : Config 9) :
    slice (state c u) i y = stretch c (slice u i (c • y)) := by
  funext x
  unfold slice state stretch
  congr 2
  funext j
  simp only [Pi.smul_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk]
  cases j using Fin.succAboveCases i <;> simp

theorem pairs_eq : pairDensity (state c u) = fun x => c^31 * pairDensity u (c • x) := by
  funext x
  simp only [pairDensity,state,Pi.smul_apply,distance hc,mul_inv,← Finset.mul_sum]
  field_simp

private theorem integral_space (f : Space → ℝ) :
    (∫ x, f (c • x)) = (c^3)⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg _ f c (hR := hc.le)]
  simp [Space]

theorem integral_config {n : ℕ} (f : Config n → ℝ) :
    (∫ x, f (c • x)) = (c^(n*3))⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg _ f c (hR := hc.le)]
  simp [Config,Space,Module.finrank_pi_fintype]

private theorem integral_kin (h : Slice v) :
    (∫ x, kin (stretch c v) x) = c^29 * ∫ x, kin v x := by
  rw [kinetic hc h,integral_const_mul,integral_space hc]
  field_simp

private theorem integral_attract (a : Space) :
    (∫ x, attraction a (stretch c v) x) = c^28 * ∫ x, attraction (c • a) v x := by
  rw [nucleus hc,integral_const_mul,integral_space hc]
  field_simp

theorem trial (h : Trial spin u) : Trial spin (state c u) := by
  have hm : (fun x => state c u x ^ 2) = fun x => c^30 * (u (c • x))^2 := by
    funext x
    unfold state
    ring
  have ha := Measure.quasiMeasurePreserving_smul (volume : Measure (Config 9)) hc.ne'
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij hs x
    change c^15 * u ((c • x) ∘ Equiv.swap i j) = -(c^15 * u (c • x))
    rw [h.exchange i j hij hs,mul_neg]
  · rw [hm]
    exact (h.mass.comp_smul hc.ne').const_mul _
  · rw [hm,integral_const_mul,integral_config hc (fun y => u y^2),h.unit]
    norm_num
    field_simp
  · intro i
    filter_upwards [ha.ae (h.regular i)] with y hy
    rw [slice_eq]
    exact regular hc hy
  · intro i
    apply ((h.kfinite i).comp_smul hc.ne' |>.const_mul (c^29)).congr
    filter_upwards [ha.ae (h.regular i)] with y hy
    rw [slice_eq,integral_kin hc hy]
  · intro i a
    apply ((h.pfinite i (c • a)).comp_smul hc.ne' |>.const_mul (c^28)).congr
    filter_upwards with y
    rw [slice_eq,integral_attract hc]
  · rw [pairs_eq hc]
    exact (h.pairs.comp_smul hc.ne').const_mul _

def half (v : Space → ℝ) := (∫ x, kin v x)/2
def T (u : Wave 10) := ∑ i : Fin 10, ∫ y, half (slice u i y)

omit hc in
theorem T_nonneg (u : Wave 10) : 0 ≤ T u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)

omit hc in
theorem undo (hc : c ≠ 0) (u : Wave 10) : state c (state c⁻¹ u) = u := by
  funext x
  simp [state,inv_smul_smul₀,hc]

theorem T_state (h : Trial spin u) : T (state c u) = c^2*T u := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (∫ y, half (slice (state c u) i y)) =
      ∫ y, c^29 * half (slice u i (c • y)) := by
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume hc.ne').ae (h.regular i)] with y hy
    rw [slice_eq,half,integral_kin hc hy,half,mul_div_assoc]
  rw [he,integral_const_mul,integral_config hc (fun y => half (slice u i y))]
  norm_num
  field_simp

variable {m : ℕ} {R S : Nuclei m}

theorem repulsion (pos : ∀ j, c • S.pos j = R.pos j) (ch : S.charge = R.charge) :
    S.repulsion = c * R.repulsion := by
  unfold Nuclei.repulsion
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pos j,← pos k,ch,distance hc,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  field_simp

private theorem one (h : Slice v) (pos : ∀ j, c • S.pos j = R.pos j)
    (ch : S.charge = R.charge) :
    oneBody S (stretch c v) = c^28 * oneBody R v + (c^29-c^28)*half v := by
  have he : (∑ j, S.charge j * ∫ x, attraction (S.pos j) (stretch c v) x) =
      c^28 * (∑ j, R.charge j * ∫ x, attraction (R.pos j) v x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_attract hc,pos,ch,mul_left_comm]
  rw [oneBody,integral_kin hc h,he,oneBody,half]
  ring

private theorem electron (h : Trial spin u) (pos : ∀ j, c • S.pos j = R.pos j)
    (ch : S.charge = R.charge) (i : Fin 10) :
    (∫ y, oneBody S (slice (state c u) i y)) =
      c * (∫ y, oneBody R (slice u i y)) + (c^2-c) * (∫ y, half (slice u i y)) := by
  have he : (∫ y, oneBody S (slice (state c u) i y)) =
      ∫ y, c^28 * oneBody R (slice u i (c • y)) + (c^29-c^28)*half (slice u i (c • y)) := by
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume hc.ne').ae (h.regular i)] with y hy
    rw [slice_eq,one hc hy pos ch]
  have hi : Integrable (fun y => half (slice u i y)) := (h.kfinite i).div_const 2
  rw [he,integral_add (((h.finite R i).comp_smul hc.ne').const_mul _)
    ((hi.comp_smul hc.ne').const_mul _),integral_const_mul,integral_const_mul,
    integral_config hc (fun y => oneBody R (slice u i y)),
    integral_config hc (fun y => half (slice u i y))]
  norm_num
  field_simp

/-- All pair interactions have degree one in inverse length. -/
theorem scale_energy (h : Trial spin u) (pos : ∀ j, c • S.pos j = R.pos j)
    (ch : S.charge = R.charge) :
    energy S (state c u) = c^2*T u + c*(energy R u - T u) := by
  have hp : (∫ x, pairDensity (state c u) x) = c * ∫ x, pairDensity u x := by
    rw [pairs_eq hc,integral_const_mul,integral_config hc]
    norm_num
    field_simp
  unfold energy T
  simp_rw [electron hc h pos ch]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp,repulsion hc pos ch]
  ring

omit hc in
theorem T_pos (h : Trial spin u) : 0 < T u := by
  have hn (i : Fin 10) (y : Config 9) : 0 ≤ half (slice u i y) :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have hi : Integrable (fun y => half (slice u 0 y)) := (h.kfinite 0).div_const 2
  have hl : (∫ y, half (slice u 0 y)) ≤ T u :=
    Finset.single_le_sum (f := fun i => ∫ y, half (slice u i y))
      (fun i _ => integral_nonneg (hn i)) (Finset.mem_univ 0)
  by_contra! ht
  have hz := (integral_eq_zero_iff_of_nonneg (hn 0) hi).mp
    (le_antisymm (hl.trans ht) (integral_nonneg (hn 0)))
  have he : (∫ y, ∫ x, slice u 0 y x ^ 2) = 0 := by
    rw [← integral_zero (α := Config 9) (G := ℝ) (μ := volume)]
    apply integral_congr_ae
    filter_upwards [hz,h.regular 0] with y hy hs
    change half (slice u 0 y) = 0 at hy
    have hi' := (hs.reg 0).square
    have hn' : 0 ≤ inverseSquare 0 (slice u 0 y) :=
      fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hb := hardy (hs.reg 0) hs.kinetic
    unfold half at hy
    have hv := (integral_eq_zero_iff_of_nonneg hn' hi').mp
      (le_antisymm (by linarith) (integral_nonneg hn'))
    apply (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hs.mass).mpr
    filter_upwards [hv,show ∀ᵐ x : Space, x ≠ 0 from by simp [ae_iff]] with x hx hx'
    exact (div_eq_zero_iff.mp hx).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr hx')))
  linarith only [he,(slice_mass h 0).2]

end ShapeAnalysis.Schrodinger.Dilation
