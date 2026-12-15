import ShapeAnalysis.Numerics.FEM.FanMoments

/-! Exact Gram matrices of the equilibrated reconstruction on the centroid fan. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Matrix Intval2Lean
open scoped MatrixOrder
namespace ShapeAnalysis.FEM.Reference.Fan
open ShapeAnalysis.FEM.Frame

def V : Verified.Conforming domain frame.pencil :=
  (frame.conforming_with_shape center).choose

def trial : CellData →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun z _ := mean z / 4
  map_add' z w := by ext; simp [mean_add,add_div]
  map_smul' r z := by ext; simp [mean_smul, mul_div_assoc]

def defect (z : CellData) := frame.flux z - gradZero domain (V.embed (trial z))

theorem pairing (z : CellData) (y : Fin 1 → ℝ) :
    inner ℝ (frame.flux z) (gradZero _ (V.embed y)) = y 0 * mean z * (3/2) := by
  rw [frame.balance center, L2.inner_def]
  let T := frame.tent center
  let v := frame.offset z
  trans ∫ x, y 0 * (mean z * T.height x + T.slope x v * T.height x) ∂domain.measure
  · apply integral_congr_ae
    filter_upwards [frame.load_ae center z,(frame.conforming_with_shape center).choose_spec y]
      with x hx hy
    change valueZero _ (V.embed y) x = y 0 * T.height x at hy
    rw [hx,hy,Real.inner_apply]
    change (mean z + T.slope x v) * (y 0 * T.height x) = _
    ring
  have hi : Integrable (fun x => T.slope x v * T.height x) domain.measure := by
    obtain ⟨C,hC⟩ := domain.isBounded_carrier.isCompact_closure.exists_bound_of_continuousOn
      T.cont.continuousOn
    exact ((frame.chosen_mem v center).integrable (by norm_num)).mul_bdd
      T.cont.aestronglyMeasurable ((ae_inside domain).mono fun x hx => hC x (subset_closure hx))
  rw [integral_const_mul,integral_add ((int_cont domain T.cont).const_mul _) hi,
    integral_const_mul,T.height_integral frame.euler,T.height_times_slope,volume_total]
  ring

theorem energy (y : Fin 1 → ℝ) :
    ‖gradZero domain (V.embed y)‖^2 = 6 * y 0 ^ 2 := by
  rw [V.stiffness,matrices.1]
  simp [dotProduct,mulVec_diagonal]
  ring

/-- The trial solves the discrete Poisson equation for every cell load. -/
theorem orthogonal (z : CellData) (y : Fin 1 → ℝ) :
    inner ℝ (defect z) (gradZero domain (V.embed y)) = 0 := by
  have h := energy (trial z + y)
  rw [map_add,map_add,norm_add_sq_real,energy,energy,Pi.add_apply] at h
  rw [defect,inner_sub_left,pairing]
  simp only [trial,LinearMap.coe_mk,AddHom.coe_mk] at h ⊢
  linarith

theorem offset_coords (z : CellData) :
    frame.offset z 0 = z 0 - mean z ∧ frame.offset z 1 = z 1 - mean z := by
  simp [offset,mean,frame,Fin.sum_univ_three]
  constructor <;> ring

theorem defect_norm_sq (z : CellData) :
    ‖defect z‖^2 = (z 0^2 + z 1^2 + z 2^2)/4 - ((z 0 + z 1 - 2*z 2)/6)^2 := by
  rw [defect,norm_sub_sq_real,flux_norm_sq,pairing,energy,
    (offset_coords z).1,(offset_coords z).2]
  simp only [trial,LinearMap.coe_mk,AddHom.coe_mk,mean,Fin.sum_univ_three]
  ring

def M : Reals 3 3 := diagonal fun _ => 3/2
def r : CellData := ![1/6,1/6,-1/3]
def G : Reals 3 3 := (1/6:ℝ) • M - vecMulVec r r

theorem load_gram (z : CellData) : ‖frame.load center z‖^2 = z ⬝ᵥ M.mulVec z := by
  rw [frame.load_norm_sq center,area]
  simp [M,mean,dotProduct,mulVec_diagonal,Fin.sum_univ_three]
  ring

theorem defect_gram (z : CellData) : ‖defect z‖^2 = z ⬝ᵥ G.mulVec z := by
  rw [defect_norm_sq]
  simp [G,M,r,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem psd : ((1/6:ℝ) • M - G).PosSemidef := by
  rw [G,sub_sub_cancel]
  simpa using posSemidef_vecMulVec_self_star r

theorem sharp {K : ℝ} (h : ∀ z, ‖defect z‖^2 ≤ K * ‖frame.load center z‖^2) :
    1/6 ≤ K := by
  have ht := h ![1,-1,0]
  rw [defect_norm_sq,frame.load_norm_sq center,area] at ht
  norm_num [mean,Fin.sum_univ_three,show (![1,-1,0] : CellData) 2 = 0 from rfl] at ht
  linarith

end ShapeAnalysis.FEM.Reference.Fan
