# Centroid subdivision and the first eigenvalue

Consider the open triangle $T$ with vertices $(2,-1),(-1,2),(-1,-1)$ and homogeneous Dirichlet conditions. Its centroid is the origin. After eliminating boundary degrees of freedom the centroid value is the sole unknown.

| Quantity | Result | Proof |
|---|---|---|
| Area | $9/2$ | [Reference.area](../ShapeAnalysis/Numerics/FEM/ReferenceArea.lean) |
| Stiffness and mass | $A=[6]$, $B=[3/4]$ | [Reference.matrices](../ShapeAnalysis/Numerics/FEM/ReferenceArea.lean) |
| First Ritz value | $[8,8]$ | [Reference.ritz_enclosure](../ShapeAnalysis/Numerics/FEM/ReferenceBounds.lean) |
| Continuous level via projection | $[32/13,8]$ | [Reference.ritz_enclosure](../ShapeAnalysis/Numerics/FEM/ReferenceBounds.lean) |
| Continuous level via a direct bound | $[32/9,8]$ | [Reference.enclosure](../ShapeAnalysis/Numerics/FEM/ReferenceBounds.lean) |

## Geometry and conformity

A [Frame](../ShapeAnalysis/Numerics/FEM/Mesh.lean) has vertices $v_i$ and barycentric coordinates $w_i$. Nodal values, the partition of unity and reconstruction imply affine independence. Translate the centroid to zero so that $w_i(0)=1/3$. The closed element obtained by replacing vertex $i$ by the origin is

```math
K_i=\{x:0\le w_i(x),\quad w_i(x)\le w_j(x)\text{ for all }j\}.
```

These elements cover the closed triangle and have disjoint interiors. The nodal function $h=3\min_i w_i$ equals $3w_i$ on $K_i$. [Smooth approximations](../ShapeAnalysis/Analysis/Approximation.lean) use a smoothed positive part to approximate the minimum while keeping support inside the domain. At each interior point the values converge and the gradients eventually agree with a selected branch. Uniform bounds and dominated convergence place the pair in the zero-trace graph by [Tent.realization](../ShapeAnalysis/Analysis/ConformingHat.lean).

## Assembly

Write $p_i=3Dw_i$. On each branch $Dh(x)[x]=h(x)-1$. Integration by parts on the approximants followed by passage to the limit gives the [moments](../ShapeAnalysis/Numerics/FEM/Moments.lean)

```math
\int_T h=\frac{|T|}{3},\qquad \int_T h^2=\frac{|T|}{6}.
```

Put $c=\tfrac13\sum_i\lVert p_i\rVert^2$ and $v=\tfrac13\sum_i\lVert p_i\rVert^2v_i$. Then $\lVert p_i\rVert^2=c+p_i[v]$. The integral of the directional derivative vanishes, so [Frame.assembly](../ShapeAnalysis/Numerics/FEM/Fan.lean) gives $\int_T\lVert\nabla h\rVert^2=c|T|$. The reference gradients $(1,0),(0,1),(-1,-1)$ give $c=4/3$. Bisecting the square of side three independently determines the area. For every nondegenerate triangle, [Triangle.centroid_upper](../ShapeAnalysis/Numerics/FEM/TriangleFan.lean) yields $\lambda_1(T)\le2\sum_i\lVert p_i\rVert^2$.

## Continuous lower bounds

[lower_of_flux](../ShapeAnalysis/Numerics/FEM/Flux.lean) completes the square for compactly supported tests, then passes to $H^1_0$. If the smooth interior field $F$ satisfies $-\operatorname{div}F-\lVert F\rVert^2\ge l$, the conclusion is $l\lVert u\rVert_2^2\le\lVert\nabla u\rVert_2^2$. For the reference triangle put $a=1+x$, $b=1+y$, $c=1-x-y$ and $F=(1/a-1/c,1/b-1/c)$. Positivity and $a+b+c=3$ give

```math
-\operatorname{div}F-\lVert F\rVert^2
=\frac{2(a+b)}{abc}\ge\frac8{(a+b)c}\ge\frac{32}9.
```

The estimate also holds for projection residuals, with $C=\sqrt{9/32}$. Both endpoint negative indices vanish since $A-8B=0$. The [one-dimensional pencil](../ShapeAnalysis/Numerics/FEM/FanBounds.lean) therefore gives the exact Ritz value and a continuous lower bound of $32/13$. The direct estimate is stronger. See [refinement](refinement.md) for the sharp squared defect constant of a specific three-load reconstruction.

## Shape family

[RightTriangles](../ShapeAnalysis/Applications/RightTriangles/RightTriangles.lean) scales the two axes independently. On a cell $0\lt a\le s_i\le b$,

```math
\frac{32}{9b^2}\le\lambda_1(T_s)\le\frac8{a^2}.
```

The observations on $[1,6/5]^2$ and $[2,3]^2$ differ by at least $38/81$. Identification within either cell is a separate question.

[FixedArea](../ShapeAnalysis/Optimization/FixedArea.lean) identifies $s_0s_1=1$ with area $9/2$. Differences of reciprocal distances to the two ends of each width $3s_i$ give

```math
\lambda_1(T_s)\ge\frac8{9s_0^2}+\frac8{9s_1^2}.
```

If either scale is at most $1/3$, the first level strictly exceeds 8. [RightMinimum](../ShapeAnalysis/Optimization/RightMinimum.lean) proves continuity by comparing levels via ratios of scales. Compactness on the constraint inside $[1/3,3]^2$ and the exterior estimate imply attainment and $1/3\lt s_i\lt3$ for each minimizer. Uniqueness in this shared-library example remains separate from existence.

[Tests/FEM.lean](../Tests/FEM.lean) checks the endpoints and compares $(1/3,3)$ with $(1,1)$ at equal area. Follow [the integration guide](integration.md) to run it.
