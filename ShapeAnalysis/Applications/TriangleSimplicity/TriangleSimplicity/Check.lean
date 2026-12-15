/-! Integer-only checks. Coordinates and slopes have denominator 10^12.
The two spectral fields in a cell have denominator 10^6. -/
namespace TriangleSimplicity.Grid

def D : Nat := 1000000000000
def E : Nat := 1000000
def B : Nat := 100000000000
def radix : Nat := (D+1)*B*B

structure Row where
  lo : Nat
  hi : Nat
  first : Nat
  count : Nat
  code : Nat

def right (w : Nat) := w % radix / (B*B)
def upper (w : Nat) := w / B % B
def lower (w : Nat) := w % B

/-- The last endpoint of a row must reach the unit circle at the
smallest slope. Every preceding cell must have gap at least 0.000740. -/
def across (s : Nat) : Nat → Nat → Nat → Bool
  | 0, x, w => decide (w = 0) && decide (D^4 ≤ x*x*(D*D+s*s))
  | n+1, x, w => decide (x < right w) && decide (right w ≤ D) &&
      decide (upper w + 740 ≤ lower w) && across s n (right w) (w / radix)

def valid (r : Row) : Bool :=
  decide (0 < r.lo) && decide (r.lo < r.hi) && decide (0 < r.first) &&
  (decide (2*r.first ≤ D) || decide (10000*r.first*r.hi ≤ 262*D*D)) &&
  decide (0 < r.count) && across r.lo r.count r.first r.code

def sweep : Nat → List Row → Bool
  | s, [] => decide (173198 * D ≤ 100000 * s)
  | s, r :: rows => decide (r.lo ≤ s) && valid r && sweep r.hi rows

def start : Nat := 262 * D / 10000

/-- Entries in the local table are in increasing bin order. -/
def bins : Nat → Nat → Bool
  | 0, w => decide (w = 0)
  | n+1, w => decide (upper w + 36000000 ≤ lower w) && bins n (w / (B*B))

end TriangleSimplicity.Grid
