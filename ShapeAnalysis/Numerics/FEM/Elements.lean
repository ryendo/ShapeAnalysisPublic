import ShapeAnalysis.Numerics.FEM.P1Bounds

/-! Reference-free local elements on an arbitrary nondegenerate planar frame. -/
open Set
noncomputable section
namespace ShapeAnalysis.FEM.Frame
variable (F : Frame)

/-- Edge opposite i, specified by the vanishing barycentric coordinate. -/
def face (i : Fin 3) := {x ∈ F.hull | F.weight i x = 0}

/-- Lowest-order Raviart–Thomas field. The normal data use the unnormalized
outward covectors -∇λᵢ, hence the coefficient of x is the sum of the data. -/
def rt (q : Fin 3 → ℝ) (x : Plane) := ∑ i, q i • (x - F.vertex i)

theorem rt_shape (q : Fin 3 → ℝ) (x : Plane) :
    F.rt q x = (∑ i, q i) • x - ∑ i, q i • F.vertex i := by
  simp [rt,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]

theorem rt_trace (q : Fin 3 → ℝ) (j : Fin 3) {x : Plane} (hx : x ∈ F.face j) :
    inner ℝ (-F.normal j) (F.rt q x) = q j := by
  simp [rt, inner_sum, real_inner_smul_right, F.normal_sub, hx.2, F.node]

theorem rt_deriv (q : Fin 3 → ℝ) (x : Plane) :
    HasFDerivAt (F.rt q) ((∑ i, q i) • ContinuousLinearMap.id ℝ Plane) x := by
  simp_rw [funext (F.rt_shape q)]
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (∑ i, q i)).sub_const _

def edgeCenter (i : Fin 3) :=
  AffineMap.lineMap (F.vertex (i+1)) (F.vertex (i+2)) (1/2:ℝ)

theorem center_weight (i j : Fin 3) :
    F.weight i (F.edgeCenter j) = if i = j then 0 else 1/2 := by
  rw [edgeCenter,AffineMap.apply_lineMap,AffineMap.lineMap_apply_module,F.node,F.node]
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [smul_eq_mul] <;> norm_num

theorem center_mem (j : Fin 3) : F.edgeCenter j ∈ F.face j := by
  refine ⟨F.mem_hull.mpr fun i => ?_,by simp [center_weight]⟩
  rw [center_weight]; split <;> norm_num

theorem rt_unisolvent : Function.Injective F.rt := by
  intro p q h
  funext i
  rw [← F.rt_trace p i (F.center_mem i),h,F.rt_trace q i (F.center_mem i)]

/-- Crouzeix–Raviart interpolation using edge midpoint degrees of freedom. -/
def cr (q : Fin 3 → ℝ) (x : Plane) := ∑ i, q i * (1 - 2 * F.weight i x)

theorem cr_dof (q : Fin 3 → ℝ) (j : Fin 3) : F.cr q (F.edgeCenter j) = q j := by
  unfold cr
  rw [Finset.sum_eq_single j]
  · simp [center_weight]
  · intro i _ h
    rw [center_weight, if_neg h]; ring
  · simp

theorem cr_unisolvent : Function.Injective F.cr := by
  intro p q h
  funext i
  rw [← F.cr_dof p i,h,F.cr_dof]

theorem cr_affine (f : Plane →ᵃ[ℝ] ℝ) (x : Plane) :
    F.cr (f ∘ F.edgeCenter) x = f x := by
  have h := congrArg f (F.reconstruct x)
  have e := F.total x
  have a : f x = ∑ i, F.weight i x * f (F.vertex i) := by
    rw [congrFun f.decomp (∑ i, F.weight i x • F.vertex i)] at h
    change f.linear (∑ i, F.weight i x • F.vertex i) + f 0 = f x at h
    simp only [map_sum, map_smul,smul_eq_mul] at h
    rw [← h]
    conv_rhs =>
      arg 2
      ext i
      rw [show f (F.vertex i) = f.linear (F.vertex i) + f 0 from congrFun f.decomp _]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,e,one_mul]
  rw [a,cr, Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Function.comp_apply,edgeCenter,AffineMap.apply_lineMap]
  simp only [AffineMap.lineMap_apply_module,smul_eq_mul,
    show (0:Fin 3)+1 = 1 by decide, show (0:Fin 3)+2 = 2 by decide,
    show (1:Fin 3)+1 = 2 by decide, show (1:Fin 3)+2 = 0 by decide,
    show (2:Fin 3)+1 = 0 by decide, show (2:Fin 3)+2 = 1 by decide]
  rw [Fin.sum_univ_three] at e
  rw [show F.weight 2 x = 1 - F.weight 0 x - F.weight 1 x by linarith]
  ring

/-- Ordered barycentric words use redundant coefficients. Group equal
monomials to obtain the usual triangular Bernstein basis. -/
def word {p : ℕ} (w : Fin p → Fin 3) (x : Plane) := ∏ j, F.weight (w j) x

def bernstein {p : ℕ} (b : (Fin p → Fin 3) → ℝ) (x : Plane) :=
  ∑ w, b w * F.word w x

theorem partition (p : ℕ) (x : Plane) : ∑ w : Fin p → Fin 3, F.word w x = 1 := by
  have e := Fintype.prod_sum (κ := fun _ : Fin p => Fin 3) (fun _ i => F.weight i x)
  simpa [word,F.total] using e.symm

theorem bernstein_range {p : ℕ} {b : (Fin p → Fin 3) → ℝ} {l u : ℝ}
    (h : ∀ w, b w ∈ Icc l u) {x : Plane} (hx : x ∈ F.hull) :
    F.bernstein b x ∈ Icc l u := by
  have hw (w : Fin p → Fin 3) : 0 ≤ F.word w x :=
    Finset.prod_nonneg fun i _ => F.mem_hull.mp hx (w i)
  constructor
  · simpa [bernstein,← Finset.mul_sum,F.partition] using
      Finset.sum_le_sum (s := Finset.univ) (fun w _ => mul_le_mul_of_nonneg_right (h w).1 (hw w))
  · simpa [bernstein,← Finset.mul_sum,F.partition] using
      Finset.sum_le_sum (s := Finset.univ) (fun w _ => mul_le_mul_of_nonneg_right (h w).2 (hw w))

end ShapeAnalysis.FEM.Frame
