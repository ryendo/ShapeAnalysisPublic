# Convergence of the assembled P1 method

Fix a nondegenerate planar triangle $T$. Let $V_d$ be the [conforming P1 space](p1.md) obtained by $d$ midpoint subdivisions, with all interior vertices numbered exactly once. Write $R$ and $R_d$ for the Dirichlet and Galerkin solution operators for $-\Delta$, both acting on $L^2(T)$.

The [operator convergence theorem](../ShapeAnalysis/Numerics/FEM/P1Convergence.lean) gives $\Vert R-R_d\Vert\to0$. For every fixed one-based rank $k$, the [ordered Ritz value](../ShapeAnalysis/Numerics/FEM/P1Spectrum.lean) $\mu_{d,k}$ converges to $\lambda_k(T)$. The [quantitative estimates](#quantitative-error-bounds) bound the inverse operator error and all represented reciprocal eigenvalue errors by the same explicit multiple of $4^{-d}$.

## Ordered roots and min–max

For a symmetric stiffness matrix $A$ and a positive definite mass matrix $B$ of order $n$, the [pencil spectrum](../ShapeAnalysis/Certificates/PencilSpectrum.lean) is the unique nondecreasing list satisfying

```math
\det(A-tB)=\det(B)\prod_{j=1}^n(\mu_j-t).
```

To see uniqueness, evaluate one product at the first root of the other. Monotonicity gives both inequalities between the first roots. Cancel the common factor away from that root and use continuity there before proceeding to the next factor. This argument preserves multiplicities.

Reduction to an orthonormal basis for the mass form gives exact endpoint tests. With $n_-$ denoting the number of strictly negative directions,

```math
t\le\mu_k\iff n_-(A-tB)\le k-1,\qquad
\mu_k\le t\iff n_-(tB-A)\le n-k.
```

The [min–max theorem](../ShapeAnalysis/Numerics/FEM/RitzSpectrum.lean) identifies $\mu_k$ with the least upper bound attainable for the Rayleigh quotient on a $k$-dimensional trial space. The second test supplies a trial space at $t=\mu_k$. The first gives a vector with quotient at least $\mu_k$ in every competing space. Lean uses a zero-based matrix index and adds one for the continuum rank.

## Interpolation at a vertex

Let $D$ bound the edge lengths of $T$, and write $w_i$ for its barycentric coordinates. On a leaf $Q$ of diameter at most $h=D/2^d$, take a vertex $a$ and put $p(t)=a+t(x-a)$. For a smooth function $f$, differentiation of $tDf(p(t))[x-a]-f(p(t))$ gives

```math
f(a)-f(x)-Df(x)[a-x]=\int_0^1 tD^2 f(p(t))[x-a,x-a]\,dt.
```

Cauchy–Schwarz bounds the square by $h^4$ times the integral of $t^2\Vert D^2f(p(t))\Vert^2$. At each $t\gt0$ the image of $Q$ lies in $Q$, and the change of variables cancels the weight $t^2$ exactly in two dimensions. Thus the [integrated squared remainder](../ShapeAnalysis/Analysis/VertexEstimate.lean) at each vertex is at most $h^4\int_Q\Vert D^2f\Vert^2$. The Hessian norm here is the operator norm of the derivative of $Df$.

Affine reproduction expresses the [local gradient error](../ShapeAnalysis/Numerics/FEM/P1Estimate.lean) as the sum of the three remainders times the local barycentric gradients. Their squared norms scale by $4^d$, including in a reversed child. For smooth $f$ on the plane vanishing along the three edges, the [assembly proof](../ShapeAnalysis/Numerics/FEM/P1Interpolation.lean) matches the vertex interpolant with the actual pencil and yields

```math
\|\nabla(I_df-f)\|_2^2\le\frac{A_T}{4^d}\int_T\|D^2f\|^2,\qquad
A_T=3D^4\sum_{i=1}^3\|\nabla w_i\|^2.
```

## Compactness and uniform error

Approximate any $u\in H^1_0(T)$ first by a compactly supported smooth test, then by its nodal interpolants at all sufficiently fine depths. This gives energy approximation for each fixed $u$.

To obtain a uniform result, suppose an energy-orthogonal residual $w\perp_a V_d$ violates $\Vert w\Vert_2\le C\Vert\nabla w\Vert_2$ for $C\gt0$. Normalize $\Vert w\Vert_2=1$. Its graph norm is at most $1+1/C$. Rellich compactness supplies a finite $L^2$ cover of this ball by balls of radius $1/2$. For every center $g$, approximate $Rg$ in energy to within $C/2$ by some $v_g\in V_d$. One depth threshold suffices for the finite set of centers.

Choose a center with $\Vert g-w\Vert_2\lt1/2$. Then $(g,w)\gt1/2$, while the weak equation and orthogonality give

```math
(g,w)=(\nabla(Rg-v_g),\nabla w)<1/2.
```

This contradiction proves the uniform residual inequality. The [Galerkin energy identity](../ShapeAnalysis/Numerics/FEM/Galerkin.lean) is $\Vert\nabla(Rg-R_dg)\Vert_2^2=(g,Rg-R_dg)$. For $C\ge0$ it gives the equivalence

```math
\|w\|_2\le C\|\nabla w\|_2\quad(w\perp_a V_d)
\quad\Longleftrightarrow\quad \|R-R_d\|\le C^2.
```

For the reverse implication take $g=w$ and pair the gradient of $Rw-R_dw$ with $\nabla w$. The [Ritz comparison](../ShapeAnalysis/Numerics/FEM/RitzSpectrum.lean) gives $0\le\lambda_k^{-1}-\mu_{d,k}^{-1}\le C^2$ simultaneously for all represented ranks. Positivity allows inversion at each fixed rank.

## Smooth Poisson loads

The [duality argument](../ShapeAnalysis/Certificates/P1Rate.lean) needs a dense set of loads $g$ for which $\nabla Rg$ agrees almost everywhere with the gradient of a smooth function $f$ vanishing on the edges and satisfying

```math
\int_T\|D^2f\|^2\le\|g\|_2^2.
```

The [density theorem](../ShapeAnalysis/Analysis/TriangleRegularity.lean) constructs this set on every nondegenerate triangle. It makes no assertion of smoothness at the vertices for arbitrary $L^2$ loads.

On the right isosceles reference triangle $S$, take potentials $f=pq$ with $p$ the positive first sine mode and $q$ smooth on the plane. These functions vanish on the three supporting lines. Every [sine mode](sine-spectrum.md) factors in this form. Its negative Laplacian is a positive multiple of the mode. Completeness therefore gives [density of the loads](../ShapeAnalysis/Analysis/TriangleLoads.lean) $-\Delta f$ in $L^2(S)$.

An affine change of coordinates introduces mixed derivatives. To control them, integrate the divergence of $(\operatorname{cof} D^2f)\nabla f$. It equals $2\det D^2f$, and the normal component of the vector field vanishes on each side because the first two tangential derivatives of $f$ vanish there. [Integration along slices](../ShapeAnalysis/Analysis/TriangleDivergence.lean) gives the [Hessian identity](../ShapeAnalysis/Analysis/TriangleHessian.lean)

```math
\int_S\det D^2f=0,\qquad
\int_S\big((f_{xx}-f_{yy})^2+4f_{xy}^2\big)=\|\Delta f\|_2^2.
```

Suppose the matrix
```math
A=\begin{pmatrix}t+u&v\\v&t-u\end{pmatrix}
```
is positive definite. Write $L_Af=-t\Delta f-u(f_{xx}-f_{yy})-2vf_{xy}$. The identity and Cauchy–Schwarz give

```math
\|L_Af-t(-\Delta f)\|_2^2\le (u^2+v^2)\|\Delta f\|_2^2,\qquad u^2+v^2<t^2.
```

If $w$ is orthogonal to every $L_Af$, then $t^2|(w,g)|^2\le(u^2+v^2)\Vert w\Vert_2^2\Vert g\Vert_2^2$ for $g=-\Delta f$. Density and continuity allow $g=w$, so $w=0$. Thus the [transformed loads](../ShapeAnalysis/Analysis/TriangleEllipticity.lean) are dense as well.

Let $e:T\to S$ be an affine equivalence with linear part $L$. For $F=f\circ e$, the [chain rule](../ShapeAnalysis/Analysis/AffineHessian.lean) gives $-\Delta F=(L_{LL^\mathsf{T}}f)\circ e$ and $\det D^2F=(\det L)^2(\det D^2f)\circ e$. The [change of variables](../ShapeAnalysis/Analysis/TriangleTransport.lean) preserves density and the zero integral of the Hessian determinant. The pointwise bound $\Vert D^2F\Vert^2\le(\Delta F)^2-2\det D^2F$ now gives the required estimate. The factor $p\circ e$ supplies the zero trace in the Sobolev graph. The [weak equation](../ShapeAnalysis/Analysis/SmoothPoisson.lean) identifies the gradient with that of $R(-\Delta F)$.

## Quantitative error bounds

Put $K=A_T/4^d$. Pair an energy-orthogonal residual $w$ with each load $g$ above and subtract the gradient of the nodal interpolant. The interpolation estimate bounds $|(g,w)|$ by $\sqrt K\thinspace\Vert g\Vert_2\Vert\nabla w\Vert_2$. Continuity extends this bound to $g=w$. The [triangle estimates](../ShapeAnalysis/Certificates/TriangleRate.lean) give

```math
\|R-R_d\|\le K,\qquad 0\le\lambda_k^{-1}-\mu_{d,k}^{-1}\le K
```

for every represented rank. A certified interval $0\le l\le\mu_{d,k}\le u$ yields $l/(1+lK)\le\lambda_k\le u$. Conversely, an independent bound $\lambda_k\le B$ with $KB\lt1$ gives an absolute error estimate before assembly. Indeed, $\mu_{d,k}-\lambda_k\le K\lambda_k\mu_{d,k}$ implies

```math
0\le\mu_{d,k}-\lambda_k\le\frac{KB^2}{1-KB}.
```

For the full mesh, [`Frame.projection_error` and `Frame.projection_bounds`](../ShapeAnalysis/Certificates/TriangleProjection.lean) take $D$ to be the longest edge and use the complete enumeration of interior nodes. Thus the triangle and depth determine $C_d$ without any supplied error estimate. For every represented rank $k$,

```math
C_d=\frac{\sqrt{A_T}}{2^d},\qquad
\frac{\mu_{d,k}}{1+C_d^2\mu_{d,k}}\le\lambda_k(T)\le\mu_{d,k}.
```

For rational vertices, `RatTriangle.rateCost d D₂ 1` computes $K$ using a bound $D_2$ on the **squared** edge lengths. On the reference triangle $A_T=432$. The [regression proofs](../Tests/P1Convergence.lean) give $\Vert R-R_8\Vert\le27/4096$ and, using $\lambda_2\le11$, an absolute error at depth 12 of at most $3267/1048279$ for the second level.

## Inverse observations

The [ratio API](../ShapeAnalysis/Inverse/P1Ratios.lean) uses the first three Ritz values on one mesh of depth $d+2$. All three ranks exist even for $d=0$. Their two ratios converge to $r(T)=(\lambda_2/\lambda_1,\lambda_3/\lambda_1)$. For each pair of triangles, distinct limiting ratios are equivalent to eventual separation by a fixed positive margin. The margin may depend on the pair.

Let a finite candidate set contain $T$, and suppose every noncongruent candidate has ratio distance at least $\gamma$ from $r(T)$. If a measurement has distance at most $\delta$ from $r(T)$ and the fitting error above the smallest discrete residual is at most $\varepsilon$, then $2\delta+\varepsilon\lt\gamma$ guarantees recovery up to congruence on all sufficiently fine grids. The same depth threshold works throughout the noise ball. Establishing a separation margin on a given candidate set is a separate obligation.

For an explicit test at a fixed depth $m=d+2$, let $0\lt a\le\lambda_1$ and $\lambda_3\le B$, and use $K=A_T/4^m$ with $KB\lt1$. Write $r_m$ for the two discrete ratios. The [ratio error theorem](../ShapeAnalysis/Inverse/P1Accuracy.lean) gives

```math
\|r_m-r(T)\|_\infty\le \frac{KB^2}{a(1-KB)}.
```

Indeed, the excess of each discrete ratio is bounded by the numerator error divided by $a$. In the opposite direction the discrepancy is at most $BK$ by the reciprocal estimate for the first level. Distances between discrete ratio vectors larger than the sum of their error bounds certify distinct continuous ratios.

If every candidate has ratio error at most $\rho$, then $2(\rho+\delta)+\varepsilon\lt\gamma$ suffices for recovery at that depth. The triangle inequality bounds the distance from the fitted candidate's true ratios to the target ratios by $2(\rho+\delta)+\varepsilon$. This argument requires a uniform error bound and the separation hypothesis, and works even for infinite candidate sets.
