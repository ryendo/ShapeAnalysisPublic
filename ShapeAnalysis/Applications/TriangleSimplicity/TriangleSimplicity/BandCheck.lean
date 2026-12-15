import TriangleSimplicity.BarrierCheck

/-! Piecewise constant bounds for the effective one-dimensional potential.
Heights in the scaled variable are in thousandths, energies in tenths. -/
namespace TriangleSimplicity.Band
open Barrier

structure Spec where
  lo : Int
  hi : Int
  b : Int

def Spec.ok (s : Spec) :=
  decide (0 ≤ s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.b ∧ s.b*s.hi < 296000)

/-- The test at dimensionless distance x/m from the tip. -/
def floorOK (s : Spec) (x m v : Int) : Bool :=
  decide (0 < m ∧ -10000*s.b ≤ v ∧
    (1000*m ≤ s.lo*x ∨
     29600*(10000*s.b+v)*(1000*m-s.lo*x)^2 ≤
       (29600*100000+s.hi*min v 0)*(9860*x*(2000*m-s.lo*x))))

def side (s : Spec) (a b x y v : Int) : Bool :=
  (decide (y ≤ 0) && floorOK s (-64*y) (P*(64+b)) v) ||
  (decide (0 ≤ x) && floorOK s (64*x) (P*(64-a)) v)

def step (x y p q r v : Int) : Bool :=
  let h := y-x
  decide (x < y ∧ 2*P^2*(q-p)+h*p^2 ≤ h*1000*P*v ∧
    P^2*(r-p)+h*q^2 ≤ h*1000*P*v ∧ 2*P^2*(r-q)+h*r^2 ≤ h*1000*P*v)

def chain (s : Spec) (a b z : Int) (finish : Bool) : Int → Int → List Nat → Bool
  | x, p, [] => decide (x = z) && (!finish || decide (0 ≤ p) || decide (1000*(P*(64-a)) ≤ s.lo*(64*z)))
  | x, p, w::ws =>
    let u := w / scale
    let v := last w
    side s a b x (endX u) v && step x (endX u) p (mid u) (last u) v &&
      chain s a b z finish (endX u) (last u) ws

structure Run where
  a : Int
  b : Int
  l : Int
  c : Int
  d : Int
  r : Int
  one : List Nat
  two : List Nat
  three : List Nat

def valid (s : Spec) (u : Run) : Bool :=
  decide (0 ≤ u.a ∧ u.a < u.b ∧ u.b ≤ 64 ∧ u.l < 0 ∧ 0 < u.r) &&
  side s u.a u.b u.l u.l 0 &&
  side s u.a u.b u.r u.r 0 &&
  chain s u.a u.b u.c false u.l 0 u.one &&
  chain s u.a u.b u.d false u.c (220*P) u.two &&
  chain s u.a u.b u.r true u.d (220*P) u.three

def cover (s : Spec) : Int → List Run → Bool
  | i, [] => decide (i = 64)
  | i, u::us => decide (u.a = i) && valid s u && cover s u.b us

end TriangleSimplicity.Band
