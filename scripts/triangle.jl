#!/usr/bin/env julia
# Generate a proof, using exact arithmetic throughout the search.
# The Lean checker rebuilds both matrices independently from the mesh.
const Q = Rational{BigInt}

function coordinate(s)
    occursin(r"^[+-]?[0-9]+(/[0-9]+|\.[0-9]+)?$", s) ||
        error("expected an integer, fraction or fixed-point decimal")
    if occursin('/', s)
        a,b = parse.(BigInt, split(s, '/'))
        b > 0 || error("zero denominator")
        return a // b
    end
    a = split(s, '.')
    return parse(BigInt, join(a)) // big(10)^(length(a) == 2 ? length(a[2]) : 0)
end

function geometry(x, y)
    det = (x[1]-x[3])*(y[2]-y[3]) - (x[2]-x[3])*(y[1]-y[3])
    iszero(det) && error("degenerate triangle")
    dx = (y[[2,3,1]]-y[[3,1,2]]) ./ det
    dy = (x[[3,1,2]]-x[[2,3,1]]) ./ det
    G = dx*transpose(dx) + dy*transpose(dy)
    D = maximum((x[i]-x[j])^2 + (y[i]-y[j])^2 for i in 1:3, j in 1:3)
    return G,D
end

function assemble(x, y, depth)
    G,D = geometry(x,y)
    N = 2^depth
    labels = [[i-j, j+1, N-i-1] for i in 1:N-2 for j in 0:i-1]
    n = length(labels)
    A = zeros(Q,n,n)
    M = zeros(Q,n,n)
    for i in 1:n, j in 1:n
        if i == j
            A[i,j] = 2 * sum(G[k,k] for k in 1:3)
            M[i,j] = 1 // N^2
        else
            t = labels[i]-labels[j]
            sum(abs,t) == 2 || continue
            A[i,j] = 2 * G[argmax(t),argmin(t)]
            M[i,j] = 1 // (6*N^2)
        end
    end
    a = argmax([G[i,i] for i in 1:3])
    return A, M, D, a, G[a,a]
end

function factor(A)
    n = size(A,1)
    W = zeros(Q,n,n)
    p = zeros(Q,n)
    for i in 1:n
        p[i] = A[i,i] - sum((W[k,i]^2*p[k] for k in 1:i-1); init=zero(Q))
        iszero(p[i]) && return nothing
        W[i,i] = 1
        for j in i+1:n
            W[i,j] = (A[i,j] - sum((W[k,i]*p[k]*W[k,j] for k in 1:i-1);
                                  init=zero(Q))) / p[i]
        end
    end
    return (; W,p)
end

function enclose(A, M, rank, digits)
    lo = zero(Q)
    L = factor(A)
    isnothing(L) && error("invalid stiffness")
    hi = one(Q)
    while true
        U = factor(hi*M - A)
        !isnothing(U) && count(<(0), U.p) <= size(A,1)-rank && break
        hi *= 2
    end
    U = factor(hi*M - A)
    while (hi-lo)*big(10)^digits > 1
        # Skip singular leading minors, including exact eigenvalues.
        den = 2
        while true
            t = lo + (hi-lo) * (div(den,2)//den)
            C = factor(A - t*M)
            if !isnothing(C)
                if count(<(0), C.p) < rank
                    lo,L = t,C
                else
                    hi,U = t,(; W=C.W,p=-C.p)
                end
                break
            end
            den = den == 2 ? 3 : den+2
        end
    end
    return lo,hi,L,U
end

rat(x) = denominator(x) == 1 ? string(numerator(x)) : "$(numerator(x))/$(denominator(x))"
vecstr(xs) = "![" * join(xs,",") * "]"
function emit(name, C)
    n = length(C.p)
    support = [findall(!iszero, C.W[1:j-1,j]) for j in 1:n]
    sets = [isempty(s) ? "∅" : "{" * join(s .- 1,",") * "}" for s in support]
    rows = [vecstr(rat.(C.W[i,:])) for i in 1:n]
    println("def $name : LDL $n where")
    println("  support := ", vecstr(sets))
    println("  weight := ", vecstr(rows))
    println("  pivot := ", vecstr(rat.(C.p)))
end

function radius(k)
    count(r) = sum((max(0, min(m-1,isqrt(r-m^2))) for m in 2:isqrt(r)); init=0)
    a,b = 0,5
    while count(b) < k
        b = Base.checked_mul(2,b)
    end
    while b-a > 1
        c = a + (b-a)÷2
        count(c) < k ? a = c : b = c
    end
    b
end

function affine_bounds(k,x,y)
    X,Y = x .- x[3],y .- y[3]
    X[1]*Y[2] != X[2]*Y[1] || error("degenerate triangle")
    a,b = X[1]^2+Y[1]^2,X[2]^2+Y[2]^2
    c = X[1]*X[2]+Y[1]*Y[2]
    d = (a-b)^2+4*c^2
    # Round the radical outwards. Increase precision until positivity is certified.
    scale = big(10)^22
    while true
        s = isqrt(fld(numerator(d)*scale^2,denominator(d)))
        t = s // scale
        t^2 < d && (t += 1 // scale)
        if t < a+b
            N = radius(k)
            lo = 2*N*coordinate("3.14159265358979323846")^2/(a+b+t)
            hi = 2*N*coordinate("3.14159265358979323847")^2/(a+b-t)
            return N,t,lo,hi
        end
        scale *= 10^6
    end
end

function emit_header(name, imports, x, y, depth, n, lo, hi, rank)
    println("""$imports
import Intval2Lean.Audit

namespace ShapeAnalysis.$name
open Verified Intval2Lean FEM FEM.Lattice
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := $(vecstr(rat.(x)))
  y := $(vecstr(rat.(y)))
  valid := by decide +kernel

def E : Numbering $depth $n := enumerate $depth
def b : Box := ⟨$(rat(lo)), $(rat(hi))⟩
def i : Fin $n := $(rank-1)""")
end

function emit_matrix(M, L, U, x, y, depth, rank, lo, hi)
    D = factor(M)
    isnothing(D) && error("singular mass factorization")
    emit_header("MatrixCertificate", "import ShapeAnalysis.Certificates.MatrixBounds",
                x, y, depth, size(M,1), lo, hi, rank)
    emit("D", D)
    emit("L", L)
    emit("U", U)
    println("""

private theorem entries : ∀ j k,
    T.stiffness E k j = T.stiffness E j k ∧
    RatTriangle.mass E j k = D.entry j k ∧
    T.stiffness E j k - b.lo * RatTriangle.mass E j k = L.entry j k ∧
    b.hi * RatTriangle.mass E j k - T.stiffness E j k = U.entry j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> decide +kernel

theorem checked :
    Indexed.RankedEigenvalue (Quad.realFactor (T.stiffness E))
      (Quad.realFactor (RatTriangle.mass E)) i b :=
  matrixBounds (T.stiffness E) (RatTriangle.mass E) i b D L U
    (fun j k => (entries j k).1) (fun j k => (entries j k).2.1) (by decide +kernel)
    (fun j k => (entries j k).2.2.1) (fun j k => (entries j k).2.2.2)
    (by decide +kernel) (by decide +kernel)

#intval2lean_check checked
end ShapeAnalysis.MatrixCertificate""")
end

function main(args)
    matrix_only = !isempty(args) && args[1] == "--matrix"
    matrix_only && (args = args[2:end])
    length(args) == 9 || error("usage: triangle.jl [--matrix] depth rank digits x0 y0 x1 y1 x2 y2")
    depth,rank,digits = parse.(Int,args[1:3])
    2 <= depth <= 4 || error("use a depth between 2 and 4 for this small dense search")
    0 <= digits <= 100 || error("use 0 to 100 digits")
    x,y = coordinate.(args[4:2:end]),coordinate.(args[5:2:end])
    A,M,D,a,g = assemble(x,y,depth)
    n = size(A,1)
    1 <= rank <= n || error("rank must lie between 1 and $n")
    lo,hi,L,U = enclose(A,M,rank,digits)
    matrix_only && return emit_matrix(M, L, U, x, y, depth, rank, lo, hi)
    r = depth + 6
    lower = lo / (1 + lo * (D/big(4)^r + inv(g)))
    N,t,alo,ahi = affine_bounds(rank,x,y)
    strip = coordinate("3.14159265358979323846")^2 * g
    # Each interior diagonal is twice the sum of the three squared gradients.
    cost = 3 * D^2 * (A[1,1] / 2) / big(4)^depth
    fine = lo / (1 + lo * cost)
    lbest = max(strip,alo,lower,fine)
    ubest = min(ahi,hi)
    lproof = lbest == strip ? "hs" : lbest == alo ? "ha.1" : lbest == lower ? "ritz.2.1" : "rate.1"
    uproof = ubest == ahi ? "ha.2" : "ritz.2.2"
    emit_header("Generated", """import ShapeAnalysis.Certificates.AffineTriangle
import ShapeAnalysis.Certificates.TriangleRate
import ShapeAnalysis.Spectrum.Strip""", x, y, depth, n, lo, hi, rank)
    emit("L", L)
    emit("U", U)
    println("""
theorem ritz :
    Indexed.RankedEigenvalue (T.frame.p1Pencil E).A (T.frame.p1Pencil E).B i b ∧
    Triangle.eigenvalue T.frame.triangle $rank ∈
      Set.Icc (($(rat(lower)) : ℚ) : ℝ) (b.hi : ℝ) := by
  have el : ∀ j k, T.stiffness E j k - b.lo * RatTriangle.mass E j k = L.entry j k := by
    intro j k
    fin_cases j <;> fin_cases k <;> decide +kernel
  have eu : ∀ j k, b.hi * RatTriangle.mass E j k - T.stiffness E j k = U.entry j k := by
    intro j k
    fin_cases j <;> fin_cases k <;> decide +kernel
  have h := T.certify E $(a-1) $r ($(rat(D))) i b L U
    (by intro j k; fin_cases j <;> fin_cases k <;> decide +kernel)
    (by decide +kernel) el eu (by decide +kernel) (by decide +kernel)
  rw [show T.lower $(a-1) $r ($(rat(D))) b.lo = $(rat(lower)) by decide +kernel] at h
  exact h

theorem rate :
    Triangle.eigenvalue T.frame.triangle $rank ∈
      Set.Icc (($(rat(fine)) : ℚ) : ℝ) (b.hi : ℝ) := by
  have h := T.certified_rate (E := E) (enumerate_full $depth) (D := $(rat(D)))
    (by intro j k; fin_cases j <;> fin_cases k <;> decide +kernel)
    i b (by decide +kernel) ritz.1
  rw [show T.rateLower $depth ($(rat(D))) b.lo = $(rat(fine)) by decide +kernel] at h
  exact h

theorem checked :
    Indexed.RankedEigenvalue (T.frame.p1Pencil E).A (T.frame.p1Pencil E).B i b ∧
    Triangle.eigenvalue T.frame.triangle $rank ∈
      Set.Icc (($(rat(lbest)) : ℚ) : ℝ) (($(rat(ubest)) : ℚ) : ℝ) := by
  have ha := T.affine_box $rank $N ($(rat(t))) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hs := T.strip_bound $(a-1) $rank
  rw [show T.affineLo $N ($(rat(t))) = $(rat(alo)) by decide +kernel,
      show T.affineHi $N ($(rat(t))) = $(rat(ahi)) by decide +kernel] at ha
  rw [show T.stripRat $(a-1) = $(rat(strip)) by decide +kernel] at hs
  exact ⟨ritz.1,$lproof,$uproof⟩

#intval2lean_check rate
#intval2lean_check checked
end ShapeAnalysis.Generated""")
end

if abspath(PROGRAM_FILE) == @__FILE__
    main(ARGS)
end
