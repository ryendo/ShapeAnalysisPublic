import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Factorial.Basic

/-! Both matrix tests are ordinary pairwise dot products of integer rows. -/

namespace TriangleSimplicity.Moments
abbrev Id := ℕ × ℕ
abbrev Table := Id → Id → ℤ

def keys : ℕ → List Id
  | 0 => [(0,0)]
  | n+1 => keys n ++ (List.range (n+2)).map fun i => (i,n+1-i)

def slot (p : Id) := (p.1+p.2)*(p.1+p.2+1)/2+p.1

def row (v : List ℤ) (p : Id) := (v[slot p]?).getD 0

abbrev Rows := List (Id × List ℤ)

def table (v : Rows) (p : Id) := row ((v[slot p]?).getD (p,[])).2

def fac (n : ℕ) : ℤ := (2*n+2).factorial
def integralZ (n i j : ℕ) : ℤ :=
  (i.factorial:ℤ)*j.factorial*(fac n / ((i+j+2).factorial:ℤ))

def gramZ (n : ℕ) (p q : Id) := integralZ n (p.1+q.1) (p.2+q.2)

def dot (f g : Id → ℤ) (l : List Id) := (l.map fun i => f i*g i).sum

def zipdot : List ℤ → List ℤ → ℤ
  | a::s,b::t => a*b + zipdot s t
  | _,_ => 0

theorem zipdot_map (f g : Id → ℤ) (l : List Id) :
    zipdot (l.map f) (l.map g) = dot f g l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [zipdot,ih,dot]

def linked (n : ℕ) (A : Table) (rs : Rows) :=
  decide (rs.map Prod.fst = keys n) &&
    rs.all fun r => decide (r.2 = (keys n).map (A r.1))

abbrev Test := Id → Id → ℤ → Bool

def block (test : Test) (rs ss : Rows) :=
  rs.all fun r => ss.all fun s => test r.1 s.1 (zipdot r.2 s.2)

theorem join {p : Test} {a b c : Rows} (ha : block p a c) (hb : block p b c) :
    block p (a ++ b) c := by
  simp only [block,List.all_append,Bool.and_eq_true] at *
  exact ⟨ha,hb⟩

def Valid (n : ℕ) (p : Test) (A B : Table) : Prop :=
  ∀ i ∈ keys n, ∀ j ∈ keys n, p i j (dot (A i) (B j) (keys n))

theorem verified {n : ℕ} {A B : Table} {p : Test} {rs ss : Rows}
    (ha : linked n A rs) (hb : linked n B ss) (e : block p rs ss) : Valid n p A B := by
  simp only [linked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,block] at *
  intro i hi j hj
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (ha.1.symm ▸ hi : i ∈ rs.map Prod.fst)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (hb.1.symm ▸ hj : j ∈ ss.map Prod.fst)
  simpa only [ha.2 r hr,hb.2 s hs,zipdot_map] using e r hr s hs

def inverseTest (n : ℕ) : Test := fun i j z => decide (z = if i=j then fac n else 0)
def invCheck (n : ℕ) (J : Table) := Valid n (inverseTest n) (gramZ n) J

def dxZ (i : Id) := (i.1+1,i.2)
def dyZ (i : Id) := (i.1,i.2+1)
def atDegree (n : ℕ) (J : Table) (i j : Id) : ℤ :=
  if i.1+i.2 ≤ n ∧ j.1+j.2 ≤ n then J i j else 0

def dirZ (n : ℕ) (J : Table) (x y : ℤ) (i j : Id) : ℤ :=
  let h := atDegree n J
  let a := (i.1:ℤ)+1
  let b := (i.2:ℤ)+1
  let c := (j.1:ℤ)+1
  let d := (j.2:ℤ)+1
  (x*x+y)*a*c*h (dxZ i) (dxZ j) -
    1000*x*(a*d*h (dxZ i) (dyZ j)+b*c*h (dyZ i) (dxZ j))+
    1000000*b*d*h (dyZ i) (dyZ j)

structure Constraint where
  c : List ℤ
  d : List ℤ

def Rnum (y : ℤ) := 11440*y
def Znum (x y t : ℤ) := t*max 1000000 (x*x+y)

def lowerZ (J K N : Table) (C : Constraint) (x y t : ℤ) (i j : Id) : ℤ :=
  let r := Rnum y
  let z := Znum x y t
  let pen := row C.c i*row C.c j+row C.d i*row C.d j
  2000000000*(z*dirZ 9 J x y i j+(r-z)*dirZ 11 N x y i j)+
    r*1000000*(20*pen-100000000*t*K i j)

def scaleZ : ℤ := 10^30
def reserve : ℤ := 10^10

def residual (M : Table) : Test := fun i j z =>
  decide (100 * |scaleZ^2*(M i j - if i=j then reserve else 0) - z| ≤ reserve*scaleZ^2)

def signCheck (M A : Table) := Valid 10 (residual M) A A

end TriangleSimplicity.Moments
