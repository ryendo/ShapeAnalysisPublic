import ShapeAnalysis.Numerics.FEM.ReferenceArea

/-! Two-parameter cells of right triangles. Their legs have lengths 3s₀ and 3s₁. -/
noncomputable section
open Set SpectralGeometry
namespace ShapeAnalysis.FEM.RightTriangles

abbrev Scales := Fin 2 → Set.Ioi (0:ℝ)

def stretch (s : Scales) : Plane ≃ᴬ[ℝ] Plane :=
  let L : Plane ≃ₗ[ℝ] Plane := {
    toFun x := WithLp.toLp 2 (fun i => (s i).val * x i)
    invFun y := WithLp.toLp 2 (fun i => (s i).val⁻¹ * y i)
    left_inv := by
      intro x
      ext i
      exact inv_mul_cancel_left₀ (show 0 < (s i).val from (s i).property).ne' _
    right_inv := by
      intro y
      ext i
      exact mul_inv_cancel_left₀ (show 0 < (s i).val from (s i).property).ne' _
    map_add' := by intro x y; ext i; exact mul_add _ _ _
    map_smul' := by intro a x; ext i; exact mul_left_comm (s i).val a _ }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv

def shape (s : Scales) := Triangle.transform Reference.frame.triangle (stretch s)

theorem mem_region (s : Scales) (x : Plane) :
    x ∈ Triangle.region (shape s) ↔
      -1 < x 0 / (s 0).val ∧ -1 < x 1 / (s 1).val ∧
        x 0 / (s 0).val + x 1 / (s 1).val < 1 := by
  have h : x ∈ stretch s '' Triangle.region Reference.frame.triangle ↔
      (stretch s).symm x ∈ Triangle.region Reference.frame.triangle := by
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · exact fun hy => ⟨_, hy, (stretch s).apply_symm_apply _⟩
  rw [shape, Triangle.region_transform, h]
  rw [Reference.coords, div_eq_inv_mul, div_eq_inv_mul]
  rfl

def cell (a b : ℝ) : Set Scales := {s | ∀ i, (s i).val ∈ Icc a b}

def first (s : Scales) := Triangle.eigenvalue (shape s) 1

theorem norm_bound {a : ℝ} (ha : 0 ≤ a) (c : Fin 2 → ℝ)
    (h : ∀ i, 0 ≤ c i ∧ c i ≤ a) (v : Plane) :
    ‖(WithLp.toLp 2 (fun i => c i * v i) : Plane)‖ ≤ a * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖c i * v i‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow, Real.norm_of_nonneg (h i).1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h i).1 (h i).2 2) (sq_nonneg _)

/-- One reference computation certifies a whole box of independent stretches. -/
theorem transport {k : SpectralIndex} {l u a b : ℝ}
    (h : Triangle.eigenvalue Reference.frame.triangle k ∈ Icc l u) (ha : 0 < a) (hab : a ≤ b) :
    EnclosesOn (cell a b) (fun s => Triangle.eigenvalue (shape s) k) (l/b^2) (u/a^2) := by
  rw [div_eq_inv_mul u, ← inv_pow]
  refine Triangle.affine_enclosure_on _ _ _ stretch h (ha.trans_le hab) (inv_pos.mpr ha).le ?_ ?_
  · intro s hs v
    exact norm_bound (ha.le.trans hab) (fun i => (s i).val)
      (fun i => ⟨ha.le.trans (hs i).1, (hs i).2⟩) v
  · intro s hs v
    exact norm_bound (inv_pos.mpr ha).le (fun i => (s i).val⁻¹)
      (fun i => ⟨(inv_pos.mpr (ha.trans_le (hs i).1)).le,
        by simpa using one_div_le_one_div_of_le ha (hs i).1⟩) v

theorem bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    EnclosesOn (cell a b) first ((32/9) / b^2) (8 / a^2) :=
  transport Reference.enclosure ha hab

theorem small : EnclosesOn (cell 1 (6/5)) first (200/81) 8 := by
  convert bounds (a := 1) (b := 6/5) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem large : EnclosesOn (cell 2 3) first (32/81) 2 := by
  convert bounds (a := 2) (b := 3) (by norm_num) (by norm_num) using 1 <;> norm_num

/-- The certified gap separates observations and rules out a minimizing
shape in the small cell whenever a large one is feasible. -/
theorem gap {s t : Scales} (hs : s ∈ cell 1 (6/5)) (ht : t ∈ cell 2 3) :
    first t + 38/81 ≤ first s := by
  linarith only [(small hs).1, (large ht).2]

theorem distinguish {s t : Scales} (hs : s ∈ cell 1 (6/5)) (ht : t ∈ cell 2 3) :
    first s ≠ first t :=
  separate id small large (Or.inr (by norm_num)) hs ht

theorem exclude {S : Set Scales} {s t : Scales} (hs : s ∈ cell 1 (6/5))
    (ht : t ∈ S ∩ cell 2 3) : ¬IsMinOn first S s := by
  intro h
  linarith only [isMinOn_iff.mp h t ht.1, gap hs ht.2]

end ShapeAnalysis.FEM.RightTriangles
