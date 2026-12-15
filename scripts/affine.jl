#!/usr/bin/env julia
# All-rank comparison, including repeated levels. No FEM solve is involved.
include("triangle.jl")

function affine(args)
    length(args) == 7 || error("usage: affine.jl rank x0 y0 x1 y1 x2 y2")
    k = parse(Int,args[1])
    k > 0 || error("rank must be positive")
    x,y = coordinate.(args[2:2:end]),coordinate.(args[3:2:end])
    N,t,lo,hi = affine_bounds(k,x,y)
    println("""import ShapeAnalysis.Certificates.AffineTriangle
import Intval2Lean.Audit

namespace ShapeAnalysis.AffineCertificate
open FEM
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := $(vecstr(rat.(x)))
  y := $(vecstr(rat.(y)))
  valid := by decide +kernel

theorem checked : Triangle.eigenvalue T.frame.triangle $k ∈
    Set.Icc (($(rat(lo)) : ℚ) : ℝ) (($(rat(hi)) : ℚ) : ℝ) := by
  have h := T.affine_box $k $N ($(rat(t))) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [show T.affineLo $N ($(rat(t))) = $(rat(lo)) by decide +kernel,
      show T.affineHi $N ($(rat(t))) = $(rat(hi)) by decide +kernel] at h
  exact h

#intval2lean_check checked
end ShapeAnalysis.AffineCertificate""")
end
affine(ARGS)
