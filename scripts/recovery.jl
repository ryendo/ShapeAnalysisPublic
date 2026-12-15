# Choose outward-rounded witnesses for the quantitative inverse theorem.
# The Lean checker recomputes the bounds from the original enclosures.

function significant_down(x,digits=1)
    x > 0 || error("positive input required")
    unit = one(Q)
    while unit > x
        unit /= 10
    end
    while 10*unit <= x
        unit *= 10
    end
    unit /= big(10)^(digits-1)
    floor(BigInt,x/unit)*unit
end

function chart_window(r,p,l,u,q)
    low,high = (1+2*r)^2,(1-2*r)^2
    a = p/high
    b = (1-r)*q/low
    L,U = l/low,u/high
    a < L && U < b || return nothing
    gap = significant_down(min((L-a)/(L+a),(b-U)/(b+U)),2)
    36*r/(1-2*r) <= gap || return nothing
    C = ceil(BigInt,(8+72/gap)/(1-2*r)^4)
    (;a,b,gap,C)
end

function recovery_data(levels,exterior,rows,det)
    a,b,c,d = map(v -> maximum(abs,v),rows)
    bound = upper_root((d+b)^2+(a+c)^2)/minimum(abs,det)
    K = 10*cld(ceil(BigInt,bound),10)
    m = 1//(2*K)
    lower = levels[2].lo/levels[1].hi
    upper = levels[3].hi/levels[1].lo
    margin = 1//ceil(BigInt,inv(lower*m))
    # Reduce the radius until the secant error fits half the linear lower bound.
    for j in 2:64
        r = 1//big(10)^j
        bands = map(1:3) do i
            p = i == 1 ? zero(Q) : levels[i-1].hi
            q = i == 3 ? exterior : levels[i+1].lo
            chart_window(r,p,levels[i].lo,levels[i].hi,q)
        end
        any(isnothing,bands) && continue
        D = bands[1].C
        C = max(bands[2].C,bands[3].C)
        max(D,C)*r <= 1 || continue
        δ,t = 3*r,7*r
        5*C*r + (1+t)*5*D*r + 2*δ + 2*(δ+t) <= m*(1-δ) || continue
        triple = significant_down(margin*r*levels[1].lo/(1+upper+margin*r))
        # Bound the scale from below and its square from above. Use short
        # rational witnesses when possible, then bound both output errors.
        L,U = levels[1].lo,levels[1].hi
        low = L*(1-3*r)/(U+triple)
        s = (99//100)^2 <= low ? 99//100 : significant_down(low,2)
        A = max(101//100,U*(1+3*r)/(L-triple))
        Z = ceil(BigInt,(1+upper+margin*r)/(margin*(L-triple)))
        S = max(Z,ceil(BigInt,(U*(2+5*D*r)*Z+A)/(2*s*(L-triple))))
        return (;r,D,C,K,margin,bands,triple,s,A,Z,S)
    end
    return nothing
end

# Use exact decimal midpoints rounded to a grid finer than the observation
# radius. Retain only a radius valid for every possible exact center.
function emit_rounded(levels,r,δ,three)
    a = levels[1]
    intervals = three ? [(b.lo,b.hi) for b in levels] :
        [(b.lo/a.hi,b.hi/a.lo) for b in levels[2:3]]
    unit = one(Q)
    while 10*unit > δ
        unit /= 10
    end
    center = [unit*round(BigInt,(l+u)/(2*unit)) for (l,u) in intervals]
    loss = maximum(max(c-l,u-c) for (c,(l,u)) in zip(center,intervals))
    loss < δ || return
    ε = significant_down(δ-loss)
    name = three ? "Three" : "Ratios"
    field = three ? "firstThree" : "ratios"
    typ = three ? "ℝ × ℝ × ℝ" : "ℝ × ℝ"
    result = three ? """∃! p : Plane × Set.Ioi (0 : ℝ), ‖p.1‖ ≤ ($(rat(r)):ℝ) ∧\n      (T.frame.triangle.scaledVary p).firstThree = w""" :
        "∃! z : Plane, ‖z‖ ≤ ($(rat(r)):ℝ) ∧ (T.frame.triangle.vary z).ratios = w"
    obs = "(hw : dist w $(field)Center ≤ ($(rat(ε)):ℝ))"
    println("""noncomputable def $(field)Center : $typ := ($(join(rat.(center),",")))

theorem rounded$(name)InRange {w : $typ}
    $obs :
    dist w T.frame.triangle.$field ≤ ($(rat(δ)):ℝ) := by
  simp only [Prod.dist_eq,max_le_iff,$(field)Center] at hw ⊢""")
    println(three ? "  refine ⟨?_,?_,?_⟩" : "  refine ⟨?_,?_⟩")
    for (k,c) in enumerate(center)
        coord = three ? ("1","2.1","2.2")[k] : string(k)
        B = three ? "⟨Level$k.lo,Level$k.hi⟩" : (k == 1 ? "enclosure.second" : "enclosure.third")
        h = three ? "⟨Level$k.checked.1.le,Level$k.checked.2.le⟩" : "checked.$k"
        println("  · have h := Triangle.dist_of_rounded $B ($(rat(c))) ($(rat(ε))) ($(rat(δ)))")
        println("      $h (by decide +kernel) (w := w.$coord)")
        println("    norm_num at h")
        println("    exact h hw.$coord")
    end
    println()
    println("""theorem solveRounded$name {w : $typ}
    $obs :
    $result :=
  solve$name (rounded$(name)InRange hw)

#intval2lean_check solveRounded$name
""")
end

function emit_recovery(levels,exterior,rows,det)
    data = recovery_data(levels,exterior,rows,det)
    isnothing(data) && return
    (;r,D,C,K,margin,bands,triple,s,A,Z,S) = data
    println("""def test : Triangle.RecoveryTest := ⟨$(rat(r)),$D,$C,$K,$(rat(margin))⟩
""")
    for k in 1:3
        (;a,b,gap) = bands[k]
        field = k == 1 ? "first" : "higher"
        p = k == 1 ? "0" : "Level$(k-1).hi"
        q = k == 3 ? "b" : "Level$(k+1).lo"
        hp = k == 1 ? "(by intro h; omega)" : "(fun _ => Level$(k-1).checked.2.le)"
        hq = k == 3 ? "exterior" : "Level$(k+1).checked.1.le"
        println("""theorem model$k : T.frame.triangle.LevelEstimate $k test.radius test.$field :=
  Triangle.WindowTest.estimate $(k-1) ⟨$(rat(a)),$(rat(b)),$(rat(gap))⟩
    test.radius test.$field $p Level$k.lo Level$k.hi $q
    $hp Level$k.checked $hq (by decide +kernel)
""")
    end
    println("""theorem quantitative : RecoveryOn T.frame.triangle.ratioMap test.radius test.margin :=
  test.checked Line1.slopes Line2.slopes Line3.slopes determinant checked model1 model2 model3
    (by decide +kernel) (by decide +kernel)

theorem stability {x y : Plane}
    (hx : ‖x‖ ≤ ($(rat(r)):ℝ)) (hy : ‖y‖ ≤ ($(rat(r)):ℝ)) :
    dist x y ≤ ($(rat(inv(margin))):ℝ) * dist (T.frame.triangle.vary x).ratios
      (T.frame.triangle.vary y).ratios := by
  have he : (test.margin:ℝ)⁻¹ = ($(rat(inv(margin))):ℝ) := by norm_num [test]
  rw [← he]
  exact quantitative.stable (by simpa [test] using hx) (by simpa [test] using hy)

theorem solveRatios {w : ℝ × ℝ}
    (hw : dist w T.frame.triangle.ratios ≤ ($(rat(margin*r)):ℝ)) :
    ∃! z : Plane, ‖z‖ ≤ ($(rat(r)):ℝ) ∧ (T.frame.triangle.vary z).ratios = w := by
  have hr : (test.radius:ℝ) = ($(rat(r)):ℝ) := by norm_num [test]
  rw [← hr]
  apply quantitative.solve
  rw [Triangle.ratioMap,Triangle.vary_zero]
  exact hw.trans (by norm_num [test])

theorem solveThree {w : ℝ × ℝ × ℝ}
    (hw : dist w T.frame.triangle.firstThree ≤ ($(rat(triple)):ℝ)) :
    ∃! p : Plane × Set.Ioi (0 : ℝ), ‖p.1‖ ≤ ($(rat(r)):ℝ) ∧
      (T.frame.triangle.scaledVary p).firstThree = w := by
  have hr : (test.radius:ℝ) = ($(rat(r)):ℝ) := by norm_num [test]
  rw [← hr]
  apply test.three (δ := $(rat(triple))) quantitative checked Level1.checked.1.le
    (by decide +kernel)
  exact hw.trans (by norm_num)

theorem stableThree {x y : Triangle.Parameters}
    (hx : ‖x.1‖ ≤ ($(rat(r)):ℝ)) (hy : ‖y.1‖ ≤ ($(rat(r)):ℝ))
    (hw : dist (T.frame.triangle.scaledVary x).firstThree T.frame.triangle.firstThree ≤ ($(rat(triple)):ℝ))
    (hv : dist (T.frame.triangle.scaledVary y).firstThree T.frame.triangle.firstThree ≤ ($(rat(triple)):ℝ)) :
    dist x y ≤ ($S:ℝ) * dist (T.frame.triangle.scaledVary x).firstThree
      (T.frame.triangle.scaledVary y).firstThree := by
  have h := test.stability_three ($(rat(triple))) ($(rat(s))) ($(rat(A))) $Z $S quantitative model1
    checked Level1.checked (by decide +kernel) (x := x) (y := y)
  norm_num [test] at h
  exact h hx hy hw hv

#intval2lean_check stableThree
#intval2lean_check quantitative
#intval2lean_check stability
#intval2lean_check solveRatios
#intval2lean_check solveThree
""")
    emit_rounded(levels,r,margin*r,false)
    emit_rounded(levels,r,triple,true)
end
