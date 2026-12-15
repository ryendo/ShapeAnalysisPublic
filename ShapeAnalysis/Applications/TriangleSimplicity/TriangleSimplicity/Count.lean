import TriangleSimplicity.Prune

/-! Number of remaining pairs of corner tests. -/
namespace TriangleSimplicity.Prune
open Grid
def count (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,i,w =>
    (if skip a b i (right w) then 0 else 1) + count a b n (right w) (w/radix)

def tally (r : Row) := count r.lo r.hi r.count r.first r.code

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem remaining : ((rows.filter Doublet.retained).map tally).sum = 1886 := by
  decide +kernel

end TriangleSimplicity.Prune
