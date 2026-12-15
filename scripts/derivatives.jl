#!/usr/bin/env julia
# Generate a three-level certificate for the base-preserving deformation.
include("cluster.jl")
include("recovery.jl")

# Keep the final interval calculation small. Lean checks every rounding.
const grid = big(10)^8
down(x) = floor(BigInt,x*grid)//grid
up(x) = -down(-x)
box(v) = "⟨$(rat(v[1])),$(rat(v[2]))⟩"
difference(v,w) = (v[1]-w[2],v[2]-w[1])
product(v,w) = extrema(a*b for a in v, b in w)

function emit_reading(k,d,s,C,p,table,level,line)
    (;err,prev,next) = line
    (;lo,hi) = level
    lo > 0 || error("nonpositive eigenvalue lower bound")
    m = table.M[k,k]
    # A single trial can have a higher quotient than the upper bound
    # from the entire subspace. The rate estimate needs a bound on both.
    hi = max(hi, table.E[k,k]//m)
    enclosure = "Level$k.checked"
    widen = ""
    if hi > level.hi
        enclosure = "common"
        widen = """  have common : T.frame.triangle.eigenvalue $k ∈ Set.Ioo (Level$k.lo : ℝ) (rho : ℝ) :=
    ⟨Level$k.checked.1,lt_of_lt_of_le Level$k.checked.2
      (by exact_mod_cast (show Level$k.hi ≤ rho by decide +kernel))⟩
"""
    end
    eta = upper_root(16*hi*(hi-lo+2*hi*err^2))
    grad(a) = combine(vcat([(i-1,j,c*i*C[a,1]) for (i,j,c) in p if i>0],
                           [(i,j-1,c*j*C[a,2]) for (i,j,c) in p if j>0]))
    X,Y = grad(1),grad(2)
    println("namespace Line$k")
    emit_terms("X",X)
    emit_terms("Y",Y)
    u = emit_gram("mixed",d,"X","Y",X,Y;target=nothing)
    v = emit_gram("vertical",d,"Y","Y",Y,Y;target=nothing)
    rates = map((u,v)) do N
        a = -2*N//(s^2*m)
        (down(a-eta),up(a+eta))
    end
    value = (down(lo),up(hi))
    value[1] > 0 || error("rounding lost the positive lower bound")
    strict_prev = replace(prev,".checked.2.le" => ".checked.2")
    println("""def momentsXY : Fin 2 → ℤ := ![$u,$v]
def eta : ℚ := $(rat(eta))
def reading : Triangle.Reading :=
  ⟨$(box(value)),![$(box(rates[1])),$(box(rates[2]))]⟩

private theorem horizontal : G.apply 0 (familyData.field $(k-1)) = X := by
  change G.apply 0 (shift 0 0 A.s (trial Trial$k.q)) = X
  rw [Trial$k.expanded]
  decide +kernel

private theorem verticalField : G.apply 1 (familyData.field $(k-1)) = Y := by
  change G.apply 1 (shift 0 0 A.s (trial Trial$k.q)) = Y
  rw [Trial$k.expanded]
  decide +kernel

theorem slopes : reading.Holds T.frame.triangle $k := by
  have iso : SpecGeo.IsolatedLevel T.frame.dom $k (left : ℝ) (right : ℝ) := by
    apply SpecGeo.IsolatedLevel.of_neighbors T.frame.dom $(k-1) $prev
    · exact ⟨lt_of_le_of_lt (by exact_mod_cast (show left ≤ Level$k.lo by decide +kernel))
          Level$k.checked.1,
        lt_of_lt_of_le Level$k.checked.2 (by exact_mod_cast (show Level$k.hi ≤ right by decide +kernel))⟩
    · exact $next
$(widen)  apply Family.certify_rates valid $(k-1) $k eta momentsXY reading iso checked $enclosure gradient
  · intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [horizontal]
      decide +kernel
    · rw [verticalField]
      decide +kernel
  · intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [horizontal,verticalField]
      exact mixed
    · rw [verticalField]
      exact vertical
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

theorem strictLevel : T.frame.triangle.StrictLevel $k := by
  apply Triangle.vary_strict $(k-1) (a := (left:ℝ)) (b := (right:ℝ)) $strict_prev
  · exact ⟨lt_of_le_of_lt (by exact_mod_cast (show left ≤ Level$k.lo by decide +kernel))
        Level$k.checked.1,
      lt_of_lt_of_le Level$k.checked.2 (by exact_mod_cast (show Level$k.hi ≤ right by decide +kernel))⟩
  · exact $next

#intval2lean_check slopes
#intval2lean_check strictLevel
end Line$k
""")
    return map(r -> product(r,inv.(value)),rates)
end

function emit_derivatives(d,x,y,table,levels,trials,lines,exterior)
    any(isnothing,lines) && error("three isolated levels with projection bounds required")
    det = (x[1]-x[3])*(y[2]-y[3])-(y[1]-y[3])*(x[2]-x[3])
    R = 3*[y[2]-y[3] y[3]-y[1];x[3]-x[2] x[1]-x[3]] ./ det
    s = lcm(denominator.(R))
    C = BigInt.(R .* s)
    println("""def G : Gradient := ⟨$s,$(vecstr(C[:,1])),$(vecstr(C[:,2]))⟩

theorem gradient : G.valid T := by decide +kernel
""")
    r = [emit_reading(k,d,s,C,trials[k].p,table,levels[k],lines[k]) for k=1:3]
    a,b = difference.(r[2],r[1])
    c,e = difference.(r[3],r[1])
    lo,hi = difference(product(a,e),product(b,c))
    l,h = down(lo),up(hi)
    println("""def jacobian : Intval2Lean.Box := $(box((l,h)))

theorem determinant : jacobian.Holds T.frame.triangle.logRatioDet :=
  Intval2Lean.Box.narrow (Triangle.Reading.determinant_holds
    Line1.slopes Line2.slopes Line3.slopes (by decide +kernel)) (by decide +kernel)

#intval2lean_check determinant
""")
    l <= 0 <= h && return
    side = l > 0 ? "((show (0:ℝ) < jacobian.lo by exact_mod_cast (show 0 < jacobian.lo by decide +kernel)).trans_le determinant.1).ne'" :
        "(determinant.2.trans_lt (show (jacobian.hi:ℝ) < 0 by exact_mod_cast (show jacobian.hi < 0 by decide +kernel))).ne"
    println("""theorem nonsingular : T.frame.triangle.logRatioDet ≠ 0 :=
  $side

theorem stable : T.frame.triangle.StableAtCenter :=
  Triangle.Reading.stable Line1.slopes Line2.slopes Line3.slopes nonsingular

theorem isolated :
    ∀ᶠ z in nhds (0 : Plane), (T.frame.triangle.vary z).ratios = T.frame.triangle.ratios → z = 0 :=
  stable.unique

theorem recovery : LocalRecovery T.frame.triangle.ratioMap :=
  Triangle.localRecovery Line1.strictLevel Line2.strictLevel Line3.strictLevel nonsingular

theorem recoverThree : T.frame.triangle.FirstThreeRecovery :=
  Triangle.recover_firstThree recovery

#intval2lean_check recoverThree
#intval2lean_check recovery
#intval2lean_check nonsingular
#intval2lean_check stable
#intval2lean_check isolated
""")
    emit_recovery(levels,exterior,(a,b,c,e),(l,h))
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) in (7,8) || error("usage: derivatives.jl degree x0 y0 x1 y1 x2 y2 [name]")
    cluster([ARGS[1],"3",ARGS[2:end]...];derivatives=emit_derivatives)
end
