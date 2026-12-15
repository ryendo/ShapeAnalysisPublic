#!/usr/bin/env julia
# Search for a polynomial using high precision, then check the rounded
# coefficients by exact integer moments before emitting the Lean proof.
include("triangle.jl")
using LinearAlgebra

function operator(x,y)
    G,_ = geometry(x,y)
    entries = [-9*G[1,1], -18*G[1,2], -9*G[2,2]]
    s = lcm(denominator.(entries))
    return s, numerator.(s .* entries)
end

function basis(d,s,A)
    powers = [(n-j,j) for n in 0:d-3 for j in 0:n]
    polynomials = [[(i+1,j+1,3s),(i+2,j+1,-s),(i+1,j+2,-s)] for (i,j) in powers]
    function load(p)
        g = Tuple{Int,Int,BigInt}[]
        for (i,j,c) in p
            v = div(c,s)
            i >= 2 && push!(g,(i-2,j,v*i*(i-1)*A[1]))
            push!(g,(i-1,j-1,v*i*j*A[2]))
            j >= 2 && push!(g,(i,j-2,v*j*(j-1)*A[3]))
        end
        g
    end
    return powers,polynomials,load.(polynomials)
end

function forms(d,p,g)
    fac = factorial.(big.(0:2d+2))
    moments = [i+j <= 2d ? big(3)^(i+j+2) * fac[i+1] * fac[j+1] *
        div(fac[end],fac[i+j+3]) : big(0) for i in 0:2d, j in 0:2d]
    function gram(left,right)
        w = big(0)
        for (i,j,c) in left, (k,l,b) in right
            w += c*b*moments[i+k+1,j+l+1]
        end
        w
    end
    matrix(P,Q) = [gram(u,v) for u in P, v in Q]
    return matrix(p,p),matrix(g,p),matrix(g,g)
end

# Inverse iteration on the squared residual form. The initial shift is
# only a guess. None of the floating-point data enters the certificate.
function search(M,E,W,shift)
    m,e,w = BigFloat.(M),BigFloat.(E),BigFloat.(W)
    rho = BigFloat(shift)
    v = [BigFloat((-1)^i)/i for i in axes(M,1)]
    for _ in 1:10
        H = Symmetric(w - (2*rho) * e + rho^2 * m)
        v = cholesky(H) \ (m*v)
        v ./= maximum(abs,v)
        rho = dot(v,e*v)/dot(v,m*v)
    end
    return round.(BigInt,v .* big(10)^32)
end

function setup(d,x,y)
    s,A = operator(x,y)
    powers,p,g = basis(d,s,A)
    M,E,W = forms(d,p,g)
    return (;s,A,powers,M,E,W)
end

function enclose_trial(rank,x,y,data)
    (;s,A,powers,M,E,W) = data
    _,t,left,right = affine_bounds(rank,x,y)
    prev,_,_,a = rank == 1 ? (0,t,zero(Q),zero(Q)) : affine_bounds(rank-1,x,y)
    next,_,b,_ = affine_bounds(rank+1,x,y)
    a < b || error("neighbor bounds overlap, try a different vertex order")
    z = search(M,E,W,2*left*right/(left+right))
    m,e,w = dot(z,M*z),dot(z,E*z),dot(z,W*z)
    a*m < e < b*m || error("trial lies outside the neighbor bounds")
    lower = (b*e-w)/(b*m-e)
    upper = (w-a*e)/(e-a*m)
    lower > 0 || error("nonpositive lower bound, increase the polynomial degree")
    scale = big(10)^12
    while scale*lower <= 1
        scale *= 10^6
    end
    lo = (ceil(BigInt,scale*lower)-1)//scale
    hi = (floor(BigInt,scale*upper)+1)//scale
    test(l,u) = w-(l+u)*e+l*u*m
    lo < b && a < hi && test(lo,b) < 0 && test(a,hi) < 0 ||
        error("paired residual check failed")
    return (;s,A,powers,z,m,e,w,t,prev,next,lo,hi)
end

# Match the polynomial collector in Lean. These intermediate expansions
# and partial sums are witnesses, each checked by a separate kernel proof.
function combine(terms)
    result = Tuple{Int,Int,BigInt}[]
    for (i,j,c) in reverse(terms)
        iszero(c) && continue
        k = findfirst(r -> r[1] == i && r[2] == j,result)
        if isnothing(k)
            push!(result,(i,j,c))
        else
            v = result[k][3]+c
            iszero(v) ? deleteat!(result,k) : (result[k] = (i,j,v))
        end
    end
    result
end

function expand(q,A)
    shift(i,j,c) = [(u+i,v+j,w*c) for (u,v,w) in q]
    f = combine(vcat(shift(1,1,3),shift(2,1,-1),shift(1,2,-1)))
    g = combine(vcat([(i-2,j,c*i*(i-1)*A[1]) for (i,j,c) in f if i>=2],
                     [(i-1,j-1,c*i*j*A[2]) for (i,j,c) in f if i*j>0],
                     [(i,j-2,c*j*(j-1)*A[3]) for (i,j,c) in f if j>=2]))
    return f,g
end

function emit_terms(name,p)
    terms = ["⟨$i,$j,$c⟩" for (i,j,c) in p]
    println("def $name : Terms := [\n  ",join(terms,",\n  "),"]")
end

function emit_gram(name,d,P,Q,left,right; target="M.$name")
    rows = 12
    total = big(0)
    prefix = P
    pieces = String[]
    for start in 1:rows:length(left)
        stop = min(start+rows-1,length(left))
        v = big(0)
        for (i,j,c) in left[start:stop], (k,l,b) in right
            r,t = i+k,j+l
            v += c*b*big(3)^(r+t+2)*factorial(big(r))*factorial(big(t))*
                 div(factorial(big(2d+2)),factorial(big(r+t+2)))
        end
        total += v
        id = "$(name)_$(start)"
        if stop < length(left)
            arg = "($prefix.take $rows)"
            prefix = "($prefix.drop $rows)"
            push!(pieces,"gram_split _ $rows, $id")
        else
            arg = prefix
            push!(pieces,id)
        end
        println("private theorem $id : gram $d $arg $Q = $v := by decide +kernel")
    end
    isnothing(target) && (target = string(total))
    println("private theorem $name : gram $d $P $Q = $target := by")
    println("  rw [",join(pieces,",\n    "),"]")
    println("  decide +kernel\n")
    return total
end

function emit_blocks(d,s,A,q)
    f,g = expand(q,A)
    p = [(i,j,s*c) for (i,j,c) in f]
    emit_terms("f",f)
    println("def p := shift 0 0 A.s f")
    emit_terms("g",g)
    println("""
private theorem expand_trial : trial q = f := by decide +kernel
private theorem expand_load : A.load f = g := by decide +kernel
""")
    emit_gram("mass",d,"p","p",p,p)
    emit_gram("energy",d,"g","p",g,p)
    emit_gram("squareLoad",d,"g","g",g,g)
    println("""private theorem exact_moments :
    moments $d (shift 0 0 A.s (trial q)) (A.load (trial q)) = M := by
  rw [expand_trial,expand_load]
  exact moments_eq mass energy squareLoad
""")
end

function header(x,y,data,t,name; checker="Temple")
    (;s,A) = data
    println("""import ShapeAnalysis.Certificates.$checker
import ShapeAnalysis.Inverse.RatioBoxes
import Intval2Lean.Audit

namespace ShapeAnalysis.$name
open FEM FEM.Reference.Poly
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false

def T : RatTriangle where
  x := $(vecstr(rat.(x)))
  y := $(vecstr(rat.(y)))
  valid := by decide +kernel

def A : Operator := ⟨$s,$(join(A,","))⟩
def t : ℚ := $(rat(t))
""")
end

function emit_level(d,rank,certificate)
    (;s,A,powers,z,m,e,w,prev,next,lo,hi) = certificate
    q = [(i,j,c) for ((i,j),c) in zip(powers,z) if !iszero(c)]
    check = d >= 10 ? "exact_moments" : "(by decide +kernel)"
    fit = d >= 10 ? "(by rw [expand_trial,expand_load]; decide +kernel)" : "(by decide +kernel)"
    a = rank == 1 ? "0" : "(T.affineHi $prev t)"
    lower = rank == 1 ? "(by intro h; omega)" :
        "(fun _ => (T.affine_box $(rank-1) $prev t (by decide +kernel) (by decide +kernel)\n      (by decide +kernel) (by decide +kernel)).2)"
    emit_terms("q",q)
    println("""def M : Moments := ⟨$m,
  $e,
  $w⟩
""")
    d >= 10 && emit_blocks(d,s,A,q)
    println("""theorem checked :
    Triangle.eigenvalue T.frame.triangle $rank ∈
      Set.Ioo (($(rat(lo)) : ℚ) : ℝ) (($(rat(hi)) : ℚ) : ℝ) := by
  exact T.temple $(rank-1) A $d q M $a (T.affineLo $next t) ($(rat(lo))) ($(rat(hi)))
    $lower
    (T.affine_box $(rank+1) $next t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).1
    (by decide +kernel) $fit $check (by decide +kernel)

#intval2lean_check checked
""")
end

function emit_ratios(levels; cell=false)
    bind = cell ? " {U : Triangle} (hu : T.Near radius U)" : ""
    target = cell ? "U" : "T.frame.triangle"
    proof = cell ? "(checked hu)" : "checked"
    a,b,c = levels
    gap(r,x) = max(0, x-r.hi/a.lo, r.lo/a.hi-x)
    sep = max(gap(b,2),gap(c,13//5))
    box(r) = "⟨$(rat(r.lo)), $(rat(r.hi))⟩"
    ratio(r) = "⟨$(rat(r.lo/a.hi)), $(rat(r.hi/a.lo))⟩"
    inputs = cell ? "(level1 hu) (level2 hu) (level3 hu)" :
        join(["(p := $(box(a))) (q := $(box(b)))",
              "(r := $(box(c))) ⟨Level1.checked.1.le,Level1.checked.2.le⟩",
              "⟨Level2.checked.1.le,Level2.checked.2.le⟩ ⟨Level3.checked.1.le,Level3.checked.2.le⟩"], "\n    ")
    println("""def enclosure : Triangle.RatioBox where
  second := $(ratio(b))
  third := $(ratio(c))

theorem checked$bind : enclosure.Holds (Triangle.ratios $target) := by
  exact Triangle.RatioBox.of_levels $inputs
    (by decide +kernel)

def margin : ℚ := $(rat(sep))

theorem exact_margin : enclosure.separation Triangle.RatioBox.reference = margin := by
  decide +kernel

theorem separated$bind :
    (margin : ℝ) ≤ dist (Triangle.ratios $target)
      (Triangle.ratios FEM.Reference.frame.triangle) := by
  rw [← exact_margin]
  exact Triangle.RatioBox.separation_le $proof Triangle.RatioBox.reference_holds

theorem exclude_reference$bind {δ : ℝ} (h : 2*δ < (margin : ℝ)) {z : ℝ × ℝ}
    (hz : dist z (Triangle.ratios $target) ≤ δ) :
    δ < dist z (Triangle.ratios FEM.Reference.frame.triangle) := by
  apply Triangle.RatioBox.exclude $proof Triangle.RatioBox.reference_holds _ hz
  rw [exact_margin,← two_mul]
  exact h

#intval2lean_check checked
#intval2lean_check separated
#intval2lean_check exclude_reference
""")
end

function temple(args)
    triple = !isempty(args) && args[1] == "--ratios"
    length(args) in (8,9) || error("usage: temple.jl [degree rank | --ratios degree] x0 y0 x1 y1 x2 y2 [name]")
    name = triple ? "RatioCertificate" : "TempleCertificate"
    if length(args) == 9
        occursin(r"^[A-Za-z][A-Za-z0-9_]*\z",args[9]) || error("invalid certificate name")
        name *= "." * args[9]
    end
    d = parse(Int,args[triple ? 2 : 1])
    rank = triple ? 3 : parse(Int,args[2])
    3 <= d <= 16 || error("use polynomial degree 3 through 16")
    1 <= rank <= (d-1)*(d-2)÷2 || error("rank outside the polynomial search space")
    x,y = coordinate.(args[3:2:7]),coordinate.(args[4:2:8])
    data = setup(d,x,y)
    levels = [enclose_trial(k,x,y,data) for k in (triple ? (1:3) : (rank:rank))]
    header(x,y,data,levels[1].t,name)
    if triple
        for (k,r) in enumerate(levels)
            println("namespace Level$k")
            emit_level(d,k,r)
            println("end Level$k\n")
        end
        emit_ratios(levels)
    else
        emit_level(d,rank,levels[1])
    end
    println("end ShapeAnalysis.$name")
end

if abspath(PROGRAM_FILE) == @__FILE__
    temple(ARGS)
end
