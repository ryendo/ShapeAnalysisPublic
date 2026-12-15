# One lower estimate for the whole strip

For a normalized triangle of height $0\lt y\le 0.3247$, [the combined estimate](../TriangleSimplicity/Thin.lean) gives
```math
\lambda_3-\lambda_2\ge\frac{0.4}{(2y)^{4/3}}.
```
Write $d=(2y)^{2/3}$. For $y\le0.0262$ the same lower estimate with [rescaled upper trials](Collapse.md) gives twice this bound. For larger $y$ use $0.14\le d\le0.75$. The [ten closed intervals](../TriangleSimplicity/Band.lean) in $d$ overlap at their endpoints. On each interval the upper and lower tests use a common integer $b$. They prove
```math
d^2\left(\frac{\lambda_2}{4}-\frac{\pi^2}{(2y)^2}\right)
\le\frac{b-1}{10}<\frac b{10}
\le d^2\left(\frac{\lambda_3}{4}-\frac{\pi^2}{(2y)^2}\right).
```

## A transverse estimate that varies with the slice

Use the coordinates of [the strip proof](Collapse.md). At scaled horizontal position $r$ let $N$ denote the squared vertical norm, $f$ the coefficient of the normalized first sine on the full unit interval, and $D$ the shifted vertical energy divided by $d$. Set $B=b/10$ and $z=\max(-r/(1+s),r/(1-s))$ with $s=2x-1$. On a nonempty slice we have
```math
D\ge A N,\qquad A=\frac{9.86 z(2-dz)}{(1-dz)^2},
\qquad
D\ge \frac{3\pi^2}{d}(N-f^2).
```
Let $d_+$ denote the upper endpoint of the interval and put $K=29.6/d_+$. For a proposed constant $V$ on a tile set $\theta=-\min(V,0)/K$. It suffices to check
```math
0\le\theta\le1,\qquad B+V\le(1-\theta)A.
```
Indeed, multiplying the two bounds by $1-\theta$ and $\theta$, respectively, gives $D-BN\ge V f^2$. Here one uses $N\ge f^2$. The minimum of $A$ occurs at the least allowed $z$ and $d$. [The integer test](../TriangleSimplicity/BandCheck.lean) also allows an entirely empty slice. The proof of this implication is in [BandFloor](../TriangleSimplicity/BandFloor.lean) and [BandFibre](../TriangleSimplicity/BandFibre.lean).

The formula for $A$ is regular at $d=0$, where $A=19.72z$. This permits a [first interval](../TriangleSimplicity/Band.lean) with endpoints $0$ and $0.141$ and $B=21.3$. We evaluate only the lower envelope at zero. The physical height is always positive, and $y\le0.0262$ gives $0\lt d\le0.1401$. In particular $K$ is finite. The upper trials in that range give the shifted value $21.1$, so the difference in the two shifted bounds is $0.2$.

On each tile a quadratic polynomial $F$ in Bernstein form satisfies $F'+F^2\le V$. The three coefficient tests in [BandStep](../TriangleSimplicity/BandStep.lean) imply the pointwise inequality by convexity of the square. The inequality $(Ff^2)'\le(f')^2+Vf^2$ then telescopes along the tiles. Two restarts impose two evaluations of $f$ equal to zero. If the last tile reaches the boundary of the projected support, the last boundary term vanishes even for $F\lt0$. [BandLower](../TriangleSimplicity/BandLower.lean) includes the exterior half-lines and transfers the estimate on smooth tests to the third ordered eigenvalue.

## Two trial functions with fixed horizontal scale

Use horizontal length $\rho\ell$ on each wing, where $\rho=3/8$ and $\ell=1\pm s$. The coordinate $t$ increases from zero at the apex to one at the outside end of the trial support. Write $g$ for a linear combination of the two proposed polynomials and use the amplitude $P=(4-3t)g$ with the normalized sine on the interval of height $1-3t/4$. Put
```math
M=\int_0^1 P^2,\qquad G=\int_0^1 g^2,\qquad
X=\int_0^1(P')^2+31.86G.
```
The factor $4-3t$ cancels the denominator from the moving height. Since $M\le16G$, the upper estimate $\pi^2\le9.87$ applies to the vertical difference. With $U=(b-1)/10$ the contribution to the shifted upper test after multiplication by $d$ and division by $\rho y$ is at most
```math
\frac{16d^3X}{9\ell}+\ell\bigl(9.87(16G-M)-dUM\bigr).
```
The [integral estimate](../TriangleSimplicity/BandEnergy.lean) and [Sobolev realization](../TriangleSimplicity/BandUpper.lean) use both wings of the physical triangle. Their sum is convex in $d$. At either endpoint of the interval, multiplication by the positive product of wing lengths yields a cubic in $s$ with symmetric matrix coefficients. [BandRitz](../TriangleSimplicity/BandRitz.lean) checks the sign using the four Bernstein coefficients. [BandCost](../TriangleSimplicity/BandCost.lean) proves the interpolation step and verifies linear independence at two interior points.

The fixed horizontal scale is used for the ten intervals with positive left endpoints. For the first interval the trial length shrinks with $d$, as described in [the strip construction](Collapse.md).

## Reproduction

Run `OPENBLAS_NUM_THREADS=1 python3 scripts/bands.py` in the application directory (`ShapeAnalysis/Applications/TriangleSimplicity`) to regenerate [the proposals](../TriangleSimplicity/BandData.lean). For each height interval, the search assigns each proposed window in $s$ the number of Riccati pieces it uses. A shortest path from $0$ to $1$ through the proposed windows gives the cover. The first interval uses 1,075 pieces in seven windows. The ten remaining intervals use 10,214 pieces. Floating point arithmetic selects the witnesses. The lower checks in that file and the [upper checks](../TriangleSimplicity/BandSpaces.lean) reduce to integer arithmetic in the Lean kernel. The computed endpoint signs and the coverage of each real parameter interval are both part of the proof.
