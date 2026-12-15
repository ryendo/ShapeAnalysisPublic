/-! Exact Riccati checks. The coordinates and Bernstein coefficients
are integers divided by P. Each shape interval is in units of 1/32. -/
namespace TriangleSimplicity.Barrier

def P : Int := 100000000

def scale : Nat := 100000000000
def endX (w : Nat) : Int := (w / (scale*scale) : Nat) - (50000000000 : Int)
def mid (w : Nat) : Int := (w / scale % scale : Nat) - (50000000000 : Int)
def last (w : Nat) : Int := (w % scale : Nat) - (50000000000 : Int)

def tests (k m x y p q r : Int) : Bool :=
  let h := y-x
  decide (0 < m) &&
  decide (10*m*(2*P^2*(q-p)+h*p^2) ≤ h*P*(k*x-213*m*P)) &&
  decide (10*m*(2*P^2*(r-p)+2*h*q^2) ≤ h*P*(k*(x+y)-426*m*P)) &&
  decide (10*m*(2*P^2*(r-q)+h*r^2) ≤ h*P*(k*y-213*m*P))

def tile (a b x y p q r : Int) : Bool :=
  decide (x < y) &&
  ((decide (y ≤ 0) && tests (-5664) (32+b) x y p q r) ||
   (decide (0 ≤ x) && tests 5664 (32-a) x y p q r))

def chain (a b z : Int) (final : Bool) : Int → Int → List Nat → Bool
  | x, p, [] => decide (x = z) && (!final || decide (0 ≤ p))
  | x, p, w::ws => tile a b x (endX w) p (mid w) (last w) &&
      chain a b z final (endX w) (last w) ws

structure Piece where
  lo : Int
  hi : Int
  l : Int
  c : Int
  d : Int
  r : Int
  one : List Nat
  two : List Nat
  three : List Nat

def valid (v : Piece) : Bool :=
  decide (0 ≤ v.lo) && decide (v.lo < v.hi) && decide (v.hi ≤ 32) &&
  decide (32*v.l ≤ -2*P*(32+v.hi)) &&
  decide (2*P*(32-v.lo) ≤ 32*v.r) &&
  chain v.lo v.hi v.c false v.l 0 v.one &&
  chain v.lo v.hi v.d false v.c (160*P) v.two &&
  chain v.lo v.hi v.r true v.d (160*P) v.three

def cover : Int → List Piece → Bool
  | n, [] => decide (n = 32)
  | n, v::vs => decide (n = v.lo) && valid v && cover v.hi vs

end TriangleSimplicity.Barrier
