#!/usr/bin/env julia
# Simultaneous enclosures from a common exterior bound and exact residual inertia.
include("temple.jl")

# Deterministic inverse iteration with mass orthogonalization. The search
# may fail. Only integer polynomial data and rational tests reach Lean.
function cluster_trials(data,n)
    m,e,w = BigFloat.(data.M),BigFloat.(data.E),BigFloat.(data.W)
    v = Matrix{BigFloat}(I,size(m,1),n)
    fixed = cholesky(Symmetric(w))
    function project!(j,z)
        for i in 1:j-1
            z -= dot(v[:,i],m*z) * v[:,i]
        end
        v[:,j] = z / sqrt(dot(z,m*z))
    end
    for _ in 1:16, j in 1:n
        project!(j,fixed \ (m*v[:,j]))
    end
    for j in 1:n
        for _ in 1:10
            u = v[:,j]
            rho = dot(u,e*u)/dot(u,m*u)
            H = cholesky(Symmetric(w - (2*rho)*e + rho^2*m))
            project!(j,H \ (m*u))
        end
    end
    for j in 1:n
        v[:,j] ./= v[argmax(abs.(v[:,j])),j]
    end
    round.(BigInt,v .* big(10)^24)
end

function residual_table(data,n)
    Z = cluster_trials(data,n)
    M,E,W = [Z'*a*Z for a in (data.M,data.E,data.W)]
    return (;Z,M,E,W)
end

function shifted(table,x,y)
    (;M,E,W) = table
    return factor(W - (x+y)*E + x*y*M)
end

# Keep a checked endpoint throughout. A zero pivot leaves the inertia
# unknown, so a different rational split is needed in that case.
function endpoint(table,a,b,rank,lower)
    n = size(table.M,1)
    need = lower ? n+1-rank : rank
    test(t) = lower ? shifted(table,t,b) : shifted(table,a,t)
    good,bad = lower ? (zero(Q),b) : (b,zero(Q))
    C = test(good)
    enough(C) = !isnothing(C) && count(<(0),C.p) >= need
    enough(C) || error("insufficient negative directions for rank $rank at the exterior shift")
    for _ in 1:36
        for den in 2:n+2
            t = (bad + (den-1)*good)/den
            H = test(t)
            isnothing(H) && continue
            if enough(H)
                good,C = t,H
            else
                bad = t
            end
            break
        end
    end
    return good,C
end

function cluster_search(d,n,x,y)
    data = setup(d,x,y)
    table = residual_table(data,n)
    N,t,upper,_ = affine_bounds(n+1,x,y)
    # A distant negative lower shift makes the upper estimates close to Ritz values.
    scale = big(2)^max(36,36+ndigits(denominator(upper),base=2)-ndigits(numerator(upper),base=2))
    b = fld(upper*scale,1) // scale
    a = -(big(2)^24)*b
    levels = map(1:n) do k
        lo,L = endpoint(table,a,b,k,true)
        hi,U = endpoint(table,a,b,k,false)
        0 < lo < hi || error("positive rank interval unavailable, increase the degree")
        (;lo,hi,L,U)
    end
    return (;data,table,N,t,a,b,levels)
end

function emit_trial(d,data,Z,j)
    (;s,powers,A) = data
    q = [(i,j,c) for ((i,j),c) in zip(powers,Z[:,j]) if !iszero(c)]
    f,g = expand(q,A)
    p = [(i,j,s*c) for (i,j,c) in f]
    println("namespace Trial$j")
    emit_terms("q",q)
    emit_terms("f",f)
    emit_terms("g",g)
    println("""def p := shift 0 0 A.s f

theorem expanded : trial q = f := by decide +kernel
theorem loaded : A.load f = g := by decide +kernel

theorem degrees :
    fits $d (shift 0 0 A.s (trial q)) ∧ fits $d (A.load (trial q)) := by
  rw [expanded,loaded]
  decide +kernel

end Trial$j
""")
    return (;p,g)
end

function emit_pair(i,j,d,table,polys)
    name = "Pair$(i)_$(j)"
    X,Y = "Trial$i","Trial$j"
    x,y = polys[i],polys[j]
    println("""namespace $name
def M : Moments := ⟨$(table.M[i,j]),
  $(table.E[i,j]),
  $(table.W[i,j])⟩
""")
    emit_gram("mass",d,"$X.p","$Y.p",x.p,y.p)
    emit_gram("energy",d,"$X.g","$Y.p",x.g,y.p)
    emit_gram("squareLoad",d,"$X.g","$Y.g",x.g,y.g)
    expand_both = i == j ? "$X.expanded,$X.loaded" : "$X.expanded,$Y.expanded,$X.loaded,$Y.loaded"
    println("""theorem checked :
    crossMoments $d (shift 0 0 A.s (trial $X.q)) (A.load (trial $X.q))
      (shift 0 0 A.s (trial $Y.q)) (A.load (trial $Y.q)) = M := by
  rw [$expand_both]
  change Moments.mk (gram $d $X.p $Y.p) (gram $d $X.g $Y.p) (gram $d $X.g $Y.g) = M
  rw [mass,energy,squareLoad]

end $name
""")
end

function emit_family(d,n,data,table)
    polynomials = [emit_trial(d,data,table.Z,i) for i in 1:n]
    for i in 1:n, j in i:n
        emit_pair(i,j,d,table,polynomials)
    end
    names = vecstr(["Trial$i.q" for i in 1:n])
    row(i) = vecstr(["Pair$(min(i,j))_$(max(i,j)).M" for j in 1:n])
    rows = join(row.(1:n),",\n             ")
    println("""def familyData : Family $n where
  d := $d
  op := A
  q := $names
  table := ![$rows]

theorem valid : familyData.Valid T := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro i
    fin_cases i""")
    for i in 1:n
        println("    · exact Trial$i.degrees")
    end
    println("  · intro i j hij\n    fin_cases i <;> fin_cases j")
    for i in 1:n, j in 1:n
        println(i <= j ? "    · exact Pair$(i)_$(j).checked" : "    · exact absurd hij (by decide +kernel)")
    end
    println("\n#intval2lean_check valid\n")
    return polynomials
end

function emit_rank(k,n,r)
    (;lo,hi,L,U) = r
    println("namespace Level$k")
    emit("L",L)
    emit("U",U)
    println("""
def lo : ℚ := $(rat(lo))
def hi : ℚ := $(rat(hi))

private theorem lower : familyData.Factors lo b L := by
  intro i j _
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem upper : familyData.Factors a hi U := by
  intro i j _
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checked :
    Triangle.eigenvalue T.frame.triangle $k ∈ Set.Ioo (lo : ℝ) (hi : ℝ) := by
  exact Family.enclose valid $k 0 $n a b lo hi L U (by intro h; omega)
    exterior lower upper (by decide +kernel)

#intval2lean_check checked
end Level$k
""")
end

# Round a rational square root up. Retain precision for small positive roots.
function upper_root(q)
    iszero(q) && return zero(Q)
    scale = big(10)^10
    while q*scale^2 < 10^8
        scale *= 10^6
    end
    target = numerator(q)*scale^2
    s = isqrt(fld(target,denominator(q)))
    return (s + (s^2*denominator(q) < target)) // scale
end

# For separated levels, certify the distance between two rank-one projections.
# The last window must end strictly below the exterior level.
function emit_line(k,table,levels,b)
    n = length(levels)
    z = levels[k]
    left = k == 1 ? -b : levels[k-1].hi
    right = k == n ? b - (b-z.hi)/big(2)^20 : levels[k+1].lo
    left <= z.lo && z.hi <= right < b || return
    m,e,w = table.M[k,k],table.E[k,k],table.W[k,k]
    rho = e//m
    left < rho < right || return
    err = upper_root((w//m - rho^2) / min(rho-left,right-rho)^2)
    err < 1 || return
    prev = k == 1 ? "(by intro h; omega)" : "(fun _ => Level$(k-1).checked.2.le)"
    next = k == n ? "lt_of_lt_of_le (by exact_mod_cast (show right < b by decide +kernel)) exterior" :
        "Level$(k+1).checked.1"
    println("""namespace Line$k
def left : ℚ := $(rat(left))
def right : ℚ := $(rat(right))
def rho : ℚ := $(rat(rho))
def error : ℚ := $(rat(err))

theorem checked : familyData.Approximates T $(k-1) $k error := by
  apply Family.certify_line valid $(k-1) $(k-1) left right rho error $prev
  · exact ⟨lt_of_le_of_lt (by exact_mod_cast (show left ≤ Level$k.lo by decide +kernel))
        Level$k.checked.1,
      le_trans Level$k.checked.2.le (by exact_mod_cast (show Level$k.hi ≤ right by decide +kernel))⟩
  · exact $next
  · decide +kernel

#intval2lean_check checked
end Line$k
""")
    return (;err,prev,next)
end

# Control all three displacements by a common radius. The diagonal
# entries of the gradient Gram matrix are squared Euclidean norms.
function vertex_cell(x,y,r)
    r > 0 || error("expected a positive radius")
    G,_ = geometry(x,y)
    g = upper_root.(diag(G))
    delta = sum(g)*r
    delta < 1 || error("vertex distortion must be less than one")
    return (;r,g,delta)
end

function emit_cell(cell,N,b,levels)
    (;r,g,delta) = cell
    n = length(levels)
    intervals = [(;lo=z.lo/(1+delta)^2,hi=z.hi/(1-delta)^2) for z in levels]
    println("""namespace Cell
open Intval2Lean

def radius : ℚ := $(rat(r))
def grad : Fin 3 → ℚ := $(vecstr(rat.(g)))
def delta : ℚ := $(rat(delta))

theorem distortion : T.Distortion radius grad delta := by decide +kernel
""")
    for k in 1:n
        println("""theorem level$k {U : Triangle} (hu : T.Near radius U) :
    (RatTriangle.expand delta ⟨Level$k.lo, Level$k.hi⟩).Holds (U.eigenvalue $k) :=
  T.enclose_near distortion hu $k ⟨Level$k.checked.1.le,Level$k.checked.2.le⟩
""")
    end
    println("""theorem level$(n+1) {U : Triangle} (hu : T.Near radius U) :
    (RatTriangle.expand delta ⟨b, T.affineHi $N t⟩).Holds (U.eigenvalue $(n+1)) :=
  T.enclose_near distortion hu $(n+1) ⟨exterior,
    (T.affine_box $(n+1) $N t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).2⟩
""")
    for i in 1:n
        following = i == n ? b/(1+delta)^2 : intervals[i+1].lo
        gap = following - intervals[i].hi
        gap > 0 || continue
        println("""def lowerGap$i : ℚ := $(rat(gap))

theorem gap$i {U : Triangle} (hu : T.Near radius U) :
    0 < (lowerGap$i : ℝ) ∧ (lowerGap$i : ℝ) ≤ U.eigenvalue $(i+1) - U.eigenvalue $i :=
  ⟨by exact_mod_cast (show (0:ℚ) < lowerGap$i by decide +kernel),
    RatTriangle.gap_bound (level$i hu) (level$(i+1) hu) (by decide +kernel)⟩

#intval2lean_check gap$i
""")
    end
    n >= 3 && emit_ratios(intervals[1:3];cell=true)
    println("end Cell\n")
end

function cluster(args; derivatives=nothing)
    r = nothing
    if length(args) >= 2 && args[1] == "--radius"
        r = coordinate(args[2])
        args = args[3:end]
    end
    length(args) in (8,9) || error("usage: cluster.jl [--radius r] degree count x0 y0 x1 y1 x2 y2 [name]")
    name = isnothing(derivatives) ? "ClusterCertificate" : "DerivativeCertificate"
    if length(args) == 9
        occursin(r"^[A-Za-z][A-Za-z0-9_]*\z",args[9]) || error("invalid certificate name")
        name *= "." * args[9]
    end
    d,n = parse.(Int,args[1:2])
    limit = isnothing(derivatives) ? 16 : 17
    4 <= d <= limit || error("use polynomial degree 4 through $limit")
    2 <= n <= min(6,(d-1)*(d-2)÷2) || error("use two to six trials within the polynomial dimension")
    x,y = coordinate.(args[3:2:7]),coordinate.(args[4:2:8])
    cell = isnothing(r) ? nothing : vertex_cell(x,y,r)
    (;data,table,N,t,a,b,levels) = cluster_search(d,n,x,y)
    isnothing(cell) || println("import ShapeAnalysis.Spectrum.VertexBounds")
    isnothing(derivatives) || println("import ShapeAnalysis.Certificates.Recovery")
    header(x,y,data,t,name;checker="PolynomialCluster")
    println("""open Verified

def a : ℚ := $(rat(a))
def b : ℚ := $(rat(b))

theorem exterior : (b : ℝ) ≤ Triangle.eigenvalue T.frame.triangle $(n+1) := by
  have h := T.affine_box $(n+1) $N t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact le_trans (by exact_mod_cast (show b ≤ T.affineLo $N t by decide +kernel)) h.1
""")
    trials = emit_family(d,n,data,table)
    for k in 1:n
        emit_rank(k,n,levels[k])
    end
    lines = [emit_line(k,table,levels,b) for k in 1:n]
    n >= 3 && emit_ratios(levels[1:3])
    isnothing(cell) || emit_cell(cell,N,b,levels)
    isnothing(derivatives) || derivatives(d,x,y,table,levels,trials,lines,b)
    println("end ShapeAnalysis.$name")
end

if abspath(PROGRAM_FILE) == @__FILE__
    cluster(ARGS)
end
