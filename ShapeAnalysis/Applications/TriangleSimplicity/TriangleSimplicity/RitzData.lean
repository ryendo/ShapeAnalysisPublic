/-! A two-dimensional polynomial trial space on each of seven subintervals.
All coefficients below are integers in ascending monomial order. -/
namespace TriangleSimplicity.Ritz
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Poly := List Int
structure Pair where
  f : Poly
  g : Poly

structure Patch where
  lo : Int
  hi : Int
  left : Pair
  right : Pair

def pieces : List Patch := [
  ⟨0, 32, ⟨[115568, 184510, -2767005, 1490400, 27764730, -93365244, 143321010, -121202880, 55172025, -10893740, 180626],
    [-45848, 722670, 2658375, -10662960, -62197800, 381953124, -872590740, 1084330080, -778453515, 305031260, -50744646]⟩,
   ⟨[115568, -59590, -1041480, 1649760, 2048970, -7700868, 6884640, 463920, -4930425, 3309450, -739945],
    [-45848, -452090, 842895, 2496120, -4772670, -10094112, 39122160, -52077600, 36191790, -13239580, 2028935]⟩⟩,
  ⟨32, 48, ⟨[99784, 562560, -4015035, -7678920, 102866190, -326206440, 544138140, -536804400, 313521750, -99533900, 13050271],
    [-81844, 126640, 6753960, 18918120, -388370850, 1606150476, -3351109440, 4070618880, -2928442230, 1162158140, -196721852]⟩,
   ⟨[99784, -96470, -250965, 395400, 34650, -355572, 82740, 300360, -336330, 157920, -31517],
    [-81844, -52780, 401400, -143760, -497280, 350784, 426300, -752760, 487980, -165690, 27650]⟩⟩,
  ⟨48, 56, ⟨[77448, 892110, -3806010, -23752920, 188431950, -547083684, 873576060, -830436000, 463833000, -137915950, 16183996],
    [-74561, -521140, 6043365, 79985160, -781286100, 2811104352, -5486376000, 6374325600, -4423017735, 1697941020, -278123961]⟩,
   ⟨[77448, -69380, -58635, 72720, -5040, -20916, -2520, 16200, -15705, 8050, -2222],
    [-74561, 35940, 98955, -65640, -24150, 32256, 5250, -17400, 14535, -7290, 2105]⟩⟩,
  ⟨56, 60, ⟨[-50247, -1142400, 2346840, 42359520, -255433920, 653149224, -915233760, 722949000, -288975195, 32379290, 7651648],
    [-51504, -992330, 1920780, 145762800, -1078461090, 3453406488, -6169059330, 6582860760, -4167072135, 1439241600, -207556039]⟩,
   ⟨[-50247, 42230, 13725, -9720, 1260, 3276, -1680, 1320, -45, -280, 161],
    [-51504, 37820, 21240, -11040, 1260, 252, 3990, -4080, 2970, -1170, 262]⟩⟩,
  ⟨60, 62, ⟨[27716, 1265170, -612495, -55956120, 284714850, -635214384, 721945980, -341659080, -80356005, 150631540, -44787172],
    [29102, 1207700, 2500065, -188617440, 1197881370, -3471607944, 5597482380, -5256288720, 2776013235, -713120210, 54520462]⟩,
   ⟨[27716, -22940, -3915, 480, -1260, 756, -1470, 1320, -1125, 570, -132],
    [29102, -23320, -5040, 360, -420, -756, 630, -960, 540, -120, -16]⟩⟩,
  ⟨62, 63, ⟨[-14245, -1307260, -594315, 63133680, -291044880, 580791708, -513297120, -5200440, 392319180, -298829000, 74042692],
    [15066, 1274500, 5373540, -208699800, 1217102040, -3278952684, 4813385430, -3885924240, 1493487765, -84230260, -72831357]⟩,
   ⟨[-14245, 11760, 1530, 360, 630, -504, 1050, -1080, 630, -110, -21],
    [15066, -12340, -1710, -480, -420, 0, 0, -240, 135, 30, -41]⟩⟩,
  ⟨63, 64, ⟨[0, 1326540, 1995300, -69787320, 287718900, -484683444, 210975870, 476070600, -801901890, 489424070, -111138626],
    [0, 1296320, 8519265, -224708160, 1191764280, -2901153024, 3610216050, -1952200200, -239371560, 742888870, -237251841]⟩,
   ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩⟩]

def W : Int := 5354228880

/-- Multiply by 10000-2802v. -/
def taper (p : Poly) : Poly :=
  List.zipWith (fun x y => 10000*x - 2802*y) (p ++ [0]) (0::p)

def deriv (p : Poly) : Poly := (p.zipIdx.map (fun z => z.1 * (z.2:Int))).drop 1

/-- W times the monomial integral against v^k on the unit interval.
Lengths in the certificate give denominators from 1 through 23. -/
def moment (p q : Poly) (k : Nat := 0) : Int :=
  (p.zipIdx.map fun u => u.1 * (q.zipIdx.map fun v =>
    v.1 * (W / ((u.2+v.2+k+1:Nat):Int))).sum).sum

def stiffness (p q : Poly) : Int :=
  25 * moment (deriv (taper p)) (deriv (taper q)) 0 + 354*1401^2 * moment p q 0

def slack (p q : Poly) : Int :=
  2110 * moment (taper p) (taper q) 0 -
    987 * 10000 * (40000 * moment p q 1 - 5604 * moment p q 2)

structure Sym where
  a : Int
  b : Int
  c : Int

def gram (f : Poly → Poly → Int) (p : Pair) : Sym :=
  ⟨f p.f p.f, f p.f p.g, f p.g p.g⟩

def mix (l r : Int) (p q : Sym) : Sym :=
  ⟨l*p.a+r*q.a, l*p.b+r*q.b, l*p.c+r*q.c⟩

def psd (m : Sym) : Bool :=
  decide (0 ≤ m.a) && decide (0 ≤ m.c) && decide (m.b*m.b ≤ m.a*m.c)

structure Cubic where
  a : Sym
  b : Sym
  c : Sym
  d : Sym

/-- Numerator after clearing both strictly positive wing lengths. -/
def pencil (p : Patch) : Cubic :=
  let al := gram stiffness p.left
  let ar := gram stiffness p.right
  let jl := gram slack p.left
  let jr := gram slack p.right
  ⟨mix (64^3) (-(64^3)) (mix 1 1 jl jr) (mix 1 1 al ar),
   mix 4096 4096 (mix 1 (-1) jl jr) (mix 1 (-1) al ar),
   mix (-64) (-64) jl jr, mix (-1) 1 jl jr⟩

/-- Three times the symmetric multi-affine polar form. -/
def polar (f : Cubic) (x y z : Int) : Sym :=
  mix 1 1 (mix 3 (x+y+z) f.a f.b) (mix (x*y+y*z+x*z) (3*x*y*z) f.c f.d)

def joined (p q : Poly) : Bool :=
  decide (p.length = 11) && decide (q.length = 11) && decide (p.sum = 0) &&
  decide (q.sum = 0) && decide (p.head? = q.head?)

def valid (p : Patch) : Bool :=
  let a := p.lo
  let b := p.hi
  let f := pencil p
  joined p.left.f p.right.f && joined p.left.g p.right.g &&
    decide (a < b) && psd (polar f a a a) && psd (polar f a a b) &&
    psd (polar f a b b) && psd (polar f b b b)

def cover : Int → List Patch → Bool
  | a, [] => decide (a = 64)
  | a, p::ps => decide (p.lo = a) && valid p && cover p.hi ps

theorem checked : cover 0 pieces = true := by decide +kernel

end TriangleSimplicity.Ritz
