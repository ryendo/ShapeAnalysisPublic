import ShapeAnalysis.Numerics.FEM.FanBounds

/-! The right isosceles triangle with legs of length three, centred at zero. -/
noncomputable section
open Set Matrix MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Intval2Lean
namespace ShapeAnalysis.FEM.Reference

def point (a b : ℝ) : Plane := !₂[a,b]

@[simp] theorem point_zero (a b : ℝ) : point a b 0 = a := rfl
@[simp] theorem point_one (a b : ℝ) : point a b 1 = b := rfl

def px : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
def py : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1

def faces : Fin 3 → Plane →L[ℝ] ℝ := ![px, py, -(px + py)]

def coord (p : Plane →L[ℝ] ℝ) : Plane →ᵃ[ℝ] ℝ where
  toFun x := (1 + p x)/3
  linear := (1/3:ℝ) • p.toLinearMap
  map_vadd' x y := by
    simp
    ring

def frame : Frame where
  vertex := ![point 2 (-1), point (-1) 2, point (-1) (-1)]
  weight i := coord (faces i)
  node i j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [coord, faces, px, py]
  total x := by
    simp [Fin.sum_univ_three, coord, faces]
    ring
  reconstruct x := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, coord, faces, px, py] <;> ring

theorem center (i) : frame.weight i 0 = 1/3 := by simp [frame, coord]

theorem slope (i) : frame.slope i = faces i := by
  ext x
  have h := frame.branch_eq center i x
  change 1 + frame.slope i x = 3 * ((1 + faces i x) / 3) at h
  linarith

theorem norm_proj (p : Plane →L[ℝ] ℝ) : ‖p‖^2 = p (axis 0)^2 + p (axis 1)^2 := by
  let v := (InnerProductSpace.toDual ℝ Plane).symm p
  have he (i) : p (axis i) = v i := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change inner ℝ v (EuclideanSpace.single i 1) = v i
    rw [EuclideanSpace.inner_single_right]; simp
  rw [he, he, ← (InnerProductSpace.toDual ℝ Plane).symm.norm_map p, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp [v, Real.norm_eq_abs]

theorem density : frame.density = 4/3 := by
  simp only [Frame.density, Fin.sum_univ_three, slope, norm_proj]
  rw [show faces 0 = px from rfl, show faces 1 = py from rfl, show faces 2 = -(px+py) from rfl]
  norm_num [px, py, axis]

theorem quotient : frame.quotient = 8 := by rw [Frame.quotient, density]; norm_num

theorem coords (x : Plane) :
    x ∈ Triangle.region frame.triangle ↔ -1 < x 0 ∧ -1 < x 1 ∧ x 0 + x 1 < 1 := by
  rw [frame.mem_region, Fin.forall_fin_succ]
  simp [frame, coord, faces, px, py, Fin.forall_fin_succ]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem upper : Triangle.eigenvalue frame.triangle 1 ≤ 8 :=
  (frame.upper center).trans quotient.le
end ShapeAnalysis.FEM.Reference
