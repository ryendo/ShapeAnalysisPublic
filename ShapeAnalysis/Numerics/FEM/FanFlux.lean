import ShapeAnalysis.Numerics.FEM.FanBounds
import ShapeAnalysis.Certificates.Hypercircle

/-! Equilibrated fields for the three independent cell loads of a centroid fan. -/
noncomputable section
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM
namespace Frame
variable (F : Frame) (center : ∀ i, F.weight i 0 = 1/3)

abbrev CellData := Fin 3 → ℝ

def mean (z : CellData) := (∑ i, z i) / 3
def offset (z : CellData) : Plane := (1/3:ℝ) • ∑ i, z i • F.vertex i
def loadFn (z : CellData) (x : Plane) := mean z + F.chosen x (F.offset z)
def fluxFn (z : CellData) (x : Plane) : Plane :=
  (-mean z/2) • x - (F.height x - 1/3) • F.offset z

include center in
theorem offset_eval (i : Fin 3) (z : CellData) :
    mean z + F.slope i (F.offset z) = z i := by
  simp only [mean, offset, map_smul, map_sum, F.slope_vertex center, smul_eq_mul, mul_sub, mul_ite,
    mul_zero, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

include center in
theorem load_cell (z : CellData) (i : Fin 3) (x : Plane)
    (hx : x ∈ Triangle.region (F.element center i).triangle) :
    F.loadFn z x = z i := by
  obtain ⟨j,he,hj⟩ := F.active x
  by_cases h : i = j
  · subst j
    rw [loadFn,he,F.offset_eval center]
  have ha := (F.element center i).mem_region.mp hx j
  simp [element,h] at ha
  have hb := F.height_le i x
  rw [hj, F.branch_eq center, F.branch_eq center] at hb
  linarith

include center in
theorem load_sq (z : CellData) (x : Plane) :
    (F.loadFn z x)^2 = F.loadFn (fun i => z i ^ 2) x := by
  obtain ⟨i,hi,_⟩ := F.active x
  rw [loadFn,loadFn,hi,F.offset_eval center,F.offset_eval center]

theorem chosen_mem (v : Plane) (center : ∀ i, F.weight i 0 = 1/3) :
    MemLp (fun x => F.chosen x v) 2 (Triangle.domain F.triangle).measure := by
  let Ω := Triangle.domain F.triangle
  obtain ⟨u,_,hg⟩ := (F.tent center).realization
  refine (Lp.memLp (component Ω v (gradZero Ω u))).ae_eq ?_
  filter_upwards [component_ae Ω v (gradZero Ω u), hg] with x h e
  rw [h,e,Tent.gradient,InnerProductSpace.toDual_symm_apply]
  rfl

include center in
theorem load_mem (z : CellData) :
    MemLp (F.loadFn z) 2 (Triangle.domain F.triangle).measure :=
  (memLp_const (mean z)).add (F.chosen_mem _ center)

theorem flux_cont (z : CellData) : Continuous (F.fluxFn z) := by
  unfold fluxFn height branch
  fun_prop

theorem flux_mem (z : CellData) : MemLp (F.fluxFn z) 2 (Triangle.domain F.triangle).measure := by
  let Ω := Triangle.domain F.triangle
  obtain ⟨C,hC⟩ := Ω.isBounded_carrier.isCompact_closure.exists_bound_of_continuousOn
    (F.flux_cont z).continuousOn
  exact MemLp.of_bound (F.flux_cont z).aestronglyMeasurable C
    ((ae_inside Ω).mono fun x hx => hC x (subset_closure hx))

theorem offset_add (z w : CellData) : F.offset (z+w) = F.offset z + F.offset w := by
  simp [offset,add_smul,Finset.sum_add_distrib,smul_add]

theorem offset_smul (r : ℝ) (z : CellData) : F.offset (r • z) = r • F.offset z := by
  simp only [offset,Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
  rw [smul_comm]

theorem mean_add (z w : CellData) : mean (z+w) = mean z + mean w := by
  simp [mean, Finset.sum_add_distrib,add_div]

theorem mean_smul (r : ℝ) (z : CellData) : mean (r • z) = r * mean z := by
  simp [mean,Finset.mul_sum,← mul_div_assoc]

def load : CellData →ₗ[ℝ] EuclideanL2 (Triangle.domain F.triangle) where
  toFun z := (F.load_mem center z).toLp _
  map_add' z w := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    simp [loadFn,mean_add,offset_add]
    ring
  map_smul' r z := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    simp [loadFn,mean_smul,offset_smul,mul_add]

def flux : CellData →ₗ[ℝ] EuclideanGradL2 (Triangle.domain F.triangle) where
  toFun z := (F.flux_mem z).toLp _
  map_add' z w := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    simp only [fluxFn,mean_add,offset_add,Pi.add_apply]
    module
  map_smul' r z := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    simp only [fluxFn,mean_smul,offset_smul,Pi.smul_apply]
    module

theorem load_ae (z : CellData) :
    ⇑(F.load center z) =ᵐ[(Triangle.domain F.triangle).measure] F.loadFn z := MemLp.coeFn_toLp (F.load_mem center z)

theorem flux_ae (z : CellData) :
    ⇑(F.flux z) =ᵐ[(Triangle.domain F.triangle).measure] F.fluxFn z := MemLp.coeFn_toLp (F.flux_mem z)

theorem load_norm_sq (z : CellData) :
    ‖F.load center z‖^2 = Triangle.area F.triangle * mean (fun i => z i ^ 2) := by
  rw [norm_L2_sq _ (F.load_ae center z)]
  simp only [Real.norm_eq_abs,sq_abs,F.load_sq center]
  let v := F.offset (fun i => z i ^ 2)
  have h : Integrable (fun x => F.chosen x v) (Triangle.domain F.triangle).measure :=
    (F.chosen_mem v center).integrable (by norm_num)
  unfold loadFn
  rw [integral_add (integrable_const _) h, integral_const, smul_eq_mul]
  have he : (∫ x, F.chosen x v ∂(Triangle.domain F.triangle).measure) = 0 :=
    (F.tent center).slope_integral v
  rw [he, add_zero,F.volume_domain]

end Frame

variable {Ω : EuclideanDomain 2}

private theorem tent_ibp (T : Tent Ω) (v : Plane) (φ : Test Ω) :
    (∫ x, (T.height x - 1/3) * fderiv ℝ φ x v ∂Ω.measure) =
      -(∫ x, T.slope x v * φ x ∂Ω.measure) := by
  obtain ⟨u,hv,hg⟩ := T.realization
  have h := (weak_iff Ω _ _).mp (actual_weak Ω u.val) v φ
  change inner ℝ (component Ω v (gradZero Ω u)) (valTest Ω φ) +
    inner ℝ (valueZero Ω u) (valTest Ω (derivative Ω v φ)) = 0 at h
  have h1 : inner ℝ (component Ω v (gradZero Ω u)) (valTest Ω φ) =
      ∫ x, T.slope x v * φ x ∂Ω.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [component_ae Ω v (gradZero Ω u), hg,valTest_ae Ω φ] with x hx he hf
    rw [hx,he,Tent.gradient,InnerProductSpace.toDual_symm_apply,hf,Real.inner_apply]
  have h2 : inner ℝ (valueZero Ω u) (valTest Ω (derivative Ω v φ)) =
      ∫ x, T.height x * fderiv ℝ φ x v ∂Ω.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv,valTest_ae Ω (derivative Ω v φ)] with x hx he
    rw [hx,he,Real.inner_apply,derivative_eq]
  have hi := (φ.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hz := ibp_plane (Ω := Ω) (g := fun _ => 1/3) v contDiff_const
    φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  simp [-one_div] at hz
  simp_rw [sub_mul]
  rw [integral_sub (f := fun x => T.height x * fderiv ℝ φ x v)
    (g := fun x => 1/3 * fderiv ℝ φ x v) (int_cont Ω (T.cont.mul hi)) (int_cont Ω (continuous_const.mul hi)), hz,
    sub_zero,← h1,← h2]
  linarith

namespace Frame
variable (F : Frame) (center : ∀ i, F.weight i 0 = 1/3)

/-- The flux is continuous even across the interior edges, so the weak balance
involves only the volume loads. This holds on the full Dirichlet space. -/
theorem balance (z : CellData) (w : zeroGraph (Triangle.domain F.triangle)) :
    inner ℝ (F.flux z) (gradZero _ w) = inner ℝ (F.load center z) (valueZero _ w) := by
  let Ω := Triangle.domain F.triangle
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun u => inner ℝ (F.flux z) (gradZero Ω u) =
      inner ℝ (F.load center z) (valueZero Ω u)) w ?_ ?_
  · exact isClosed_eq (continuous_const.inner (gradZero Ω).continuous)
      (continuous_const.inner (valueZero Ω).continuous)
  intro φ
  change inner ℝ (F.flux z) (gradTest Ω φ) = inner ℝ (F.load center z) (valTest Ω φ)
  let T := F.tent center
  let v := F.offset z
  have hi := φ.contDiff.continuous_fderiv (by simp)
  have hi' := (F.chosen_mem v center).integrable (by norm_num)
  have ha : Integrable (fun x => T.slope x v * φ x) Ω.measure := by
    obtain ⟨C,hC⟩ := Ω.isBounded_carrier.isCompact_closure.exists_bound_of_continuousOn
      φ.contDiff.continuous.continuousOn
    exact hi'.mul_bdd φ.contDiff.continuous.aestronglyMeasurable
      ((ae_inside Ω).mono fun x hx => hC x (subset_closure hx))
  rw [L2.inner_def, L2.inner_def]
  trans ∫ x, (-mean z/2) * fderiv ℝ φ x x - (T.height x - 1/3)*fderiv ℝ φ x v ∂Ω.measure
  · apply integral_congr_ae
    filter_upwards [F.flux_ae z,Tent.grad_ae φ] with x hx hy
    rw [hx,hy,real_inner_comm,InnerProductSpace.toDual_symm_apply,fluxFn,map_sub,map_smul,map_smul]
    rfl
  trans ∫ x, mean z * φ x + T.slope x v * φ x ∂Ω.measure
  · rw [integral_sub (f := fun x => (-mean z/2) * fderiv ℝ φ x x)
      (g := fun x => (T.height x - 1/3)*fderiv ℝ φ x v)
      (int_cont Ω (continuous_const.mul (hi.clm_apply continuous_id)))
      (int_cont Ω ((T.cont.sub continuous_const).mul (hi.clm_apply continuous_const))),
      integral_const_mul,euler_test φ.contDiff φ.hasCompactSupport φ.tsupport_subset,tent_ibp,
      integral_add (f := fun x => mean z * φ x) (int_cont Ω (continuous_const.mul φ.contDiff.continuous)) ha,integral_const_mul]
    ring
  apply integral_congr_ae
  filter_upwards [F.load_ae center z,valTest_ae Ω φ] with x hx hy
  rw [hx,hy,Real.inner_apply,loadFn,add_mul]
  rfl

end Frame
end ShapeAnalysis.FEM
