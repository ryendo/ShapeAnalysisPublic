#!/usr/bin/env julia
# Choose a sufficient depth using rational comparisons without assembling the mesh.
include("triangle.jl")

function accuracy(args)
    length(args) == 8 || error("usage: accuracy.jl rank digits x0 y0 x1 y1 x2 y2")
    rank,digits = parse.(Int,args[1:2])
    rank > 0 || error("rank must be positive")
    0 <= digits <= 100 || error("use 0 to 100 digits")
    x,y = coordinate.(args[3:2:end]),coordinate.(args[4:2:end])
    G,D = geometry(x,y)
    N,t,_,B = affine_bounds(rank,x,y)
    _,_,a,_ = affine_bounds(1,x,y)
    _,_,_,C = affine_bounds(3,x,y)
    target = 1 // big(10)^digits
    cost = 3 * D^2 * sum(G[i,i] for i in 1:3)
    d = 2
    while true
        K = cost / big(4)^d
        nodes = big(2)^d
        if (nodes-1)*(nodes-2)÷2 >= rank && K*max(B,C) < 1 &&
           K*B^2/(1-K*B) <= target && K*C^2/(1-K*C)/a <= target
            break
        end
        d += 1
    end
    println("""import ShapeAnalysis.Certificates.AffineTriangle
import ShapeAnalysis.Inverse.P1Accuracy
import Intval2Lean.Audit

namespace ShapeAnalysis.Accuracy
open FEM FEM.Lattice
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := $(vecstr(rat.(x)))
  y := $(vecstr(rat.(y)))
  valid := by decide +kernel

def D : ℚ := $(rat(D))
def t : ℚ := $(rat(t))
def tolerance : ℚ := $(rat(target))

theorem edges : ∀ i j, T.lengthSq i j ≤ D := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem eigenvalue_error :
    (T.frame.p1Pencil (enumerate $d)).values ⟨$(rank-1), by decide +kernel⟩ -
      Triangle.eigenvalue T.frame.triangle $rank ∈ Set.Icc 0 (tolerance : ℝ) := by
  have hu := T.affine_box $rank $N t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h := T.absolute_rate (enumerate_full $d) edges ⟨$(rank-1), by decide +kernel⟩
    (B := T.affineHi $N t) hu.2 (by decide +kernel)
  refine ⟨h.1,h.2.trans ?_⟩
  exact_mod_cast (show T.rateCost $d D 1 * (T.affineHi $N t)^2 /
    (1 - T.rateCost $d D 1 * T.affineHi $N t) ≤ tolerance by decide +kernel)

theorem ratios_error :
    dist (Triangle.p1Ratios T.frame.triangle $(d-2)) (Triangle.ratios T.frame.triangle) ≤
      (tolerance : ℝ) := by
  have hl := T.affine_box 1 5 t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hu := T.affine_box 3 13 t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h := T.ratios_error $(d-2) edges (a := T.affineLo 5 t) (B := T.affineHi 13 t)
    (by decide +kernel) hl.1 hu.2 (by decide +kernel)
  refine h.trans ?_
  exact_mod_cast (show T.ratioRadius $(d-2) D (T.affineLo 5 t) (T.affineHi 13 t) ≤ tolerance
    by decide +kernel)

#intval2lean_check eigenvalue_error
#intval2lean_check ratios_error
end ShapeAnalysis.Accuracy""")
end
accuracy(ARGS)
