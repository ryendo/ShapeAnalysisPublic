# Two-sided Dirichlet bounds on a polygon

**Abstract.** A conforming finite element space gives an upper bound for each represented eigenvalue. We derive the complementary lower bound from an energy projection, then verify every ingredient for an asymmetric pentagon. An independent [flux calculation](enclosures.md) gives tighter bounds for the first two levels.

## 1. The continuous and discrete problems

Let $\Omega\subset\mathbb R^2$ be a bounded nonempty open polygon and let $V=H^1_0(\Omega)$. Put

```math
a(u,v)=\int_\Omega\nabla u\cdot\nabla v,\qquad
m(u,v)=\int_\Omega uv,\qquad R(v)=\frac{a(v,v)}{m(v,v)}.
```

The weak Dirichlet problem is to find $0\ne u\in V$ and $\lambda$ with $a(u,v)=\lambda m(u,v)$ for all $v\in V$. We use the [positive, one-based ordering with multiplicity](semantics.md).

Let $\mathcal T_h$ be a conforming triangulation. With $\mathbb P_1(K)$ the affine polynomials on $K$, define

```math
V_h=\{v\in C(\overline\Omega):v|_{\partial\Omega}=0,\;
v|_K\in\mathbb P_1(K)\ \forall K\in\mathcal T_h\}.
```

For the interior nodal basis $\phi_i(p_j)=\delta_{ij}$, take $A_{ij}=a(\phi_i,\phi_j)$ and $B_{ij}=m(\phi_i,\phi_j)$. The Ritz levels $\mu_k$ are the ordered roots of $\det(A-\mu B)=0$. The [conformity record](../ShapeAnalysis/Numerics/FEM/Ritz.lean) identifies the quadratic forms of these matrices with the two integrals on $V_h\subset V$.

## 2. The projection bound

**Theorem 1** ([Liu, Theorem 2.1](https://doi.org/10.1016/j.amc.2015.03.048), conforming case). Let $P_h$ be the $a$-orthogonal projection onto $V_h$. If $\Vert w\Vert_2\le C_h\Vert \nabla w\Vert_2$ for all $w\perp_a V_h$, then for $1\le k\le \dim V_h$,

```math
\frac{\mu_k}{1+C_h^2\mu_k}\le\lambda_k(\Omega)\le\mu_k.
```

**Proof.** Restricting the minimization over $k$-planes to $V_h$ gives the upper bound. In any $k$-plane of $V$ choose a nonzero $v$ whose projection $p=P_hv$ is mass-orthogonal to the first $k-1$ Ritz vectors. There are at most $k-1$ linear constraints. For $w=v-p$ we obtain

```math
\begin{aligned}
\|v\|_2&\le \mu_k^{-1/2}\|\nabla p\|_2+C_h\|\nabla w\|_2\\{}
&\le (\mu_k^{-1}+C_h^2)^{1/2}\|\nabla v\|_2.
\end{aligned}
```

The last step uses orthogonality in energy. Min–max proves the claim, including the case $p=0$. $\square$

If a computation gives $0\le\ell\le\mu_k\le r$, monotonicity permits replacing the lower numerator and its matching denominator by $\ell$, and the upper endpoint by $r$. The [inertia test](../ShapeAnalysis/Numerics/FEM/Projection.lean#L55) needs only $n_-(A-\ell B)\le k-1$ and $n_-(rB-A)\le n-k$, where $n=\dim V_h$ and $n_-$ counts strictly negative eigenvalues.

## 3. A pentagon with three degrees of freedom

In coordinates $X=x-y/4$ and $Y=y$, put

```math
\Omega=\{0<X<3,\ 0<Y<3,\ X+Y<4\},\qquad
T=\{X>0,\ Y>0,\ X+Y<4\}.
```

The change of coordinates preserves area. Removing the two corner triangles from $T$ leaves $|\Omega|=7$. The integer grid cut by the lines $X+Y=j$ gives fourteen triangles and three interior nodes in the order $(X,Y)=(1,1),(2,1),(1,2)$.

<p align="center"><img src="figures/pentagon-mesh.svg" width="380" alt="Physical pentagon with the three numbered interior nodes and ten boundary nodes."></p>

Each discarded element has only boundary vertices. Every interior hat therefore vanishes there, as does its gradient almost everywhere. [Restriction to the pentagon](../ShapeAnalysis/Applications/Pentagon/Mesh.lean#L60-L80) preserves both Gram matrices. Dividing both by the parent area $8$ gives the [exact rational pencil](../ShapeAnalysis/Applications/Pentagon/Projection.lean).

```math
\frac A8=\frac1{128}\begin{pmatrix}58&-13&-12\\{}-13&58&-4\\{}-12&-4&58\end{pmatrix},
\qquad
\frac B8=\frac1{96}\begin{pmatrix}6&1&1\\1&6&1\\1&1&6\end{pmatrix}.
```

**Corollary 2.** For this pentagon one may take $C_h=1/\sqrt{2.9}$. Indeed, [a verified enclosure on the parent](../ShapeAnalysis/Applications/Pentagon/Parent.lean) and domain monotonicity give $\lambda_1(\Omega)\ge\lambda_1(T)\gt 2.9$. The Rayleigh inequality on all of $V$ implies the required estimate on its energy-orthogonal complement. This constant is conservative and gives no refinement rate.

[Closed Lean statements](../ShapeAnalysis/Applications/Pentagon/Projection.lean) in `ShapeAnalysis.Pentagon`

```lean
theorem ritz_second :
    (T.frame.p1Pencil E).values 1 ∈ Set.Icc (9748091/1048576) (2437023/262144)

theorem mesh_projection : space.ErrorBound (Real.sqrt 2.9)⁻¹

theorem mesh_bounds (i : Fin 3) :
    let μ := (T.frame.p1Pencil E).values i
    eigenvalue (ordinal i) ∈ Set.Icc (μ / (1 + μ / 2.9)) μ
```

Run `lake build ShapeAnalysis.Applications.Pentagon.Projection`. For a different polygon one must establish conformity and the projection inequality for that mesh. On every nondegenerate triangle, [`Frame.projection_error`](../ShapeAnalysis/Certificates/TriangleProjection.lean#L19) already supplies a [mesh-dependent bound](p1-convergence.md) at every uniform refinement depth.

## References

- X. Liu, [*A framework of verified eigenvalue bounds for self-adjoint differential operators*](https://doi.org/10.1016/j.amc.2015.03.048), *Applied Mathematics and Computation* **267** (2015), Theorem 2.1.
- X. Liu and S. Oishi, [*Verified eigenvalue evaluation for the Laplacian over polygonal domains of arbitrary shape*](https://doi.org/10.1137/120878446), *SIAM Journal on Numerical Analysis* **51** (2013), Theorem 3.3. This gives background on polygonal error estimates. The pentagon proof above uses domain comparison for its constant.
