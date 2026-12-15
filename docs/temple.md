# Direct eigenvalue enclosures on triangles

The Temple certificates use a single smooth trial function for each requested level. The proof controls the residual of the continuous Dirichlet operator. Polynomial coefficients, integrals and rank bounds all enter as checkable data.

## A sign test for the spectrum

Write $L=-\Delta$ with homogeneous Dirichlet conditions. Suppose $f\in H^1_0(T)$ and $g\in L^2(T)$ satisfy $(\nabla f,\nabla v)=(g,v)$ for every $v\in H^1_0(T)$. For $\alpha\lt\beta$, define

```math
J(\alpha,\beta)=(g-\alpha f,g-\beta f).
```

The [spectral inclusion theorem](../ShapeAnalysis/Spectrum/Temple.lean) proves that $J(\alpha,\beta)\lt0$ forces a level strictly between $\alpha$ and $\beta$. The result holds for the compact variational problem in SpecGeo.

To see the sign constraint, first suppose the counting function has the same value at both endpoints. The two nested spectral subspaces then coincide. Split $f=u+v$ by projecting onto the modes at or below $\alpha$. The [orthogonality identities](../ShapeAnalysis/Spectrum/Cluster.lean) and weak equation give $(g,u)\le\alpha\Vert u\Vert^2$ and $(g,v)\ge\beta\Vert v\Vert^2$. Expanding the square yields

```math
J(\alpha,\beta)=\|g-\alpha u-\beta v\|^2
+(\beta-\alpha)\big[\alpha\|u\|^2-(g,u)+(g,v)-\beta\|v\|^2\big]\ge0.
```

The implementation treats the upper endpoint directly. It uses the spectral space strictly below $\beta$ and the complement estimate at every threshold below $\beta$. This excludes levels at either endpoint. The [subspace argument](cluster.md#counting-by-inertia) recovers this sign test in dimension one.

To enclose rank $k$, use $a\ge\lambda_{k-1}$ when $k\gt1$ and $b\le\lambda_{k+1}$. The generator takes $a=0$ for $k=1$. For $l\lt b$ and $a\lt u$, the two tests

```math
J(l,b)<0,\qquad J(a,u)<0
```

give $l\lt\lambda_k\lt u$. Indeed the level in $(l,b)$ has rank at most $k$, while the level in $(a,u)$ has rank at least $k$. The API counts multiplicities. Lean's `SpecGeo.temple` and `RatTriangle.temple` use the predecessor $k-1$ as their natural number argument. The command line uses $k$.

## Exact moments

Let $S$ be the right isosceles triangle with vertices $(2,-1),(-1,2),(-1,-1)$. In the leg coordinates $X=1+x_0$ and $Y=1+x_1$, take

```math
p=XY(3-X-Y)\,q(X,Y)
```

with integer polynomial $q$. The affine map $e:T\to S$ has coordinates $(3w_0-1,3w_1-1)$ in the original Cartesian frame, where $w_i$ are barycentric coordinates of the rational input triangle. Put $G_{ij}=\nabla w_i\cdot\nabla w_j$ and choose a positive integer $s$ clearing the denominators of the three coefficients below. The [transport proof](../ShapeAnalysis/Numerics/FEM/PolynomialLoad.lean) realizes $f=s(p\circ e)$ in the Dirichlet graph and identifies its weak load as

```math
g=-9s\big(G_{00}p_{XX}+2G_{01}p_{XY}+G_{11}p_{YY}\big)\circ e.
```

The factor $XY(3-X-Y)$ enforces zero trace on all three edges. The [polynomial evaluator](../ShapeAnalysis/Numerics/FEM/Polynomial.lean) checks multiplication by this factor and differentiation of every monomial. In particular, the equality with the weak load holds against the entire form domain.

For a degree bound $d$ on both reference polynomials, the [moments](../ShapeAnalysis/Numerics/FEM/PolynomialMoments.lean) use

```math
(2d+2)!\int_S X^iY^j
=3^{i+j+2}i!j!\,\frac{(2d+2)!}{(i+j+2)!},\qquad i+j\le2d.
```

The quotient of factorials is an integer. The [certificate checker](../ShapeAnalysis/Certificates/Temple.lean) verifies three integers $M,E,W$ proportional to $(f,f),(g,f),(g,g)$ by the same positive factor. Consequently the sign of $J(\alpha,\beta)$ is the sign of $W-(\alpha+\beta)E+\alpha\beta M$. At degree ten and above the generator supplies explicit polynomial expansions and splits each double sum into blocks of at most twelve rows. Lean verifies the expansions, each block and the final sums.

## Search and limitations

The [Julia search](../scripts/temple.jl) starts from an affine estimate of the target level. It uses inverse iteration on the squared residual form at a moving shift and rounds the multiplier to integer coefficients. Floating-point precision affects the quality of the candidate. The proof uses only the resulting integers, exact rational inequalities and bounds on the neighboring ranks.

The generator needs $a\lt E/M\lt b$. It rounds the lower endpoint strictly below $(bE-W)/(bM-E)$ and the upper endpoint strictly above $(W-aE)/(E-aM)$. It checks the two signs again before emitting Lean source. There is no convergence assumption on the iteration. Poor angular regularity at corners, weak bounds on adjacent levels or an inaccurate trial can produce a wide interval or prevent certification. The analytic theorem allows other verified bounds on the adjacent levels.

## Three levels and noisy data

For the [degree 16 example](../Tests/Ratios.lean) on the triangle with vertices $(2,0),(0,2.01),(0,0)$ the exact decimal endpoints are

| Rank | Strict lower bound | Strict upper bound | Width |
|---|---|---|---|
| 1 | 12.275704697249 | 12.275704697254 | $5\times10^{-12}$ |
| 2 | 24.551218191193 | 24.551218191543 | $3.5\times10^{-10}$ |
| 3 | 31.917018679471 | 31.917019385875 | $7.06404\times10^{-7}$ |

The [ratio checker](../ShapeAnalysis/Inverse/RatioBoxes.lean) applies Intval2Lean interval division with the same positive first-level interval in both denominators. In the maximum norm, the distance between the true ratio vector and the reference vector $(2,13/5)$ is at least

```math
\gamma=\frac{191202955}{12275704697249}.
```

A measurement within $\delta$ of the first vector cannot lie within $\delta$ of the reference vector when $2\delta\lt\gamma$. For example, $\delta=7\times10^{-6}$ satisfies this condition. More generally, `RatioBox.recover` takes a family of certified boxes and a strict separation bound against each noncongruent candidate. These results address the tested candidates. Global injectivity of the two ratios on normalized triangles remains open.
