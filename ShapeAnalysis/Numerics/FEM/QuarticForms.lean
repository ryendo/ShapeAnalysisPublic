import ShapeAnalysis.Numerics.FEM.SimplexMoments

/-! Exact polynomial mass and energy by linearity and the simplex moments. -/
noncomputable section
open Set MeasureTheory SpectralGeometry
namespace ShapeAnalysis.FEM.Reference.Quartic

def a : C(Plane,ℝ) := ⟨side 0,continuous_const.add px.continuous⟩
def b : C(Plane,ℝ) := ⟨side 1,continuous_const.add py.continuous⟩

def I : C(Plane,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂domain.measure
  map_add' f g := integral_add (int_cont _ f.continuous) (int_cont _ g.continuous)
  map_smul' c _ := integral_const_mul c _

private theorem mul_const (f : C(Plane,ℝ)) (x : ℝ) :
    I (f * ContinuousMap.const Plane x) = I f * x := integral_mul_const _ _

private theorem mul_const_sq (f : C(Plane,ℝ)) (x : ℝ) :
    I (f * (ContinuousMap.const Plane x)^2) = I f * x^2 := by
  rw [sq, ← mul_assoc, mul_const, mul_const, sq, mul_assoc]

private theorem mul_num (f : C(Plane,ℝ)) (n : ℕ) [n.AtLeastTwo] :
    I (f * ofNat(n)) = I f * ofNat(n) := by
  change I (f * (n : C(Plane,ℝ))) = I f * (n:ℝ)
  exact integral_mul_const _ _

private def M (i j : ℕ) : ℝ :=
  3^(i+j+2) * i.factorial * j.factorial / ((i+j+2).factorial:ℝ)

private theorem ab (i j : ℕ) : I (a^i * b^j) = M i j := moment i j
private theorem left (i : ℕ) : I (a^i * b) = M i 1 := by simpa using ab i 1
private theorem right (j : ℕ) : I (a * b^j) = M 1 j := by simpa using ab 1 j
private theorem xpow (i : ℕ) : I (a^i) = M i 0 := by simpa using ab i 0
private theorem ypow (j : ℕ) : I (b^j) = M 0 j := by simpa using ab 0 j

def q (X Y Z : ℝ) : C(Plane,ℝ) :=
  ContinuousMap.const _ X + (a-b) * ContinuousMap.const _ Y +
    (a+b-2) * ContinuousMap.const _ Z

def p : C(Plane,ℝ) := a*b*(3-a-b)

set_option maxHeartbeats 3000000 in
theorem mass (X Y Z : ℝ) :
    I ((p * q X Y Z)^2) = 729/560 * X^2 + 2187/2800 * Y^2 + 729/2800 * Z^2 := by
  unfold p q
  ring_nf
  simp only [map_add, map_sub, map_neg, mul_num, mul_const_sq, mul_const, ab]
  norm_num [M, Nat.factorial]
  ring

def dx (X Y Z : ℝ) : C(Plane,ℝ) :=
  (3-a-b-a)*b * q X Y Z + p * (ContinuousMap.const _ Y + ContinuousMap.const _ Z)

def dy (X Y Z : ℝ) : C(Plane,ℝ) :=
  (3-a-b-b)*a * q X Y Z + p * (-ContinuousMap.const _ Y + ContinuousMap.const _ Z)

set_option maxHeartbeats 4000000 in
theorem stiffness (X Y Z : ℝ) :
    I (dx X Y Z ^ 2 + dy X Y Z ^ 2) =
      81/10 * X^2 + 729/70 * Y^2 + 162/35 * Z^2 + 81/35 * X * Z := by
  unfold dx dy p q
  ring_nf
  simp only [map_add, map_sub, mul_num, mul_const_sq, mul_const,
    ab, left, right, xpow, ypow]
  norm_num [M, Nat.factorial]
  ring

end ShapeAnalysis.FEM.Reference.Quartic
