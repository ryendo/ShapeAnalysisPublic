# Simultaneous enclosures for the Dirichlet Laplacian

**Abstract.** Two polynomial trials and two equilibrated fluxes give strict enclosures of the first two eigenvalues of an asymmetric pentagon. One exterior bound on the third eigenvalue suffices. We derive the count used by the certificate and compare it with a second calculation on a scalene triangle.

## 1. The domain and the result

Write $X=x-y/4$ and $Y=y$. On the open pentagon $\Omega=\lbrace 0\lt X\lt 3,\ 0\lt Y\lt 3,\ X+Y\lt 4\rbrace$ consider $-\Delta u=\lambda u$ with $u\in H^1_0(\Omega)\setminus\lbrace 0\rbrace$. The [variational levels](semantics.md) count multiplicity.

**Theorem 1.** The first two Dirichlet eigenvalues satisfy

```math
\begin{aligned}
2.963671 &< \lambda_1(\Omega) < 2.963788,\\{}
6.621099 &< \lambda_2(\Omega) < 6.625305.
\end{aligned}
```

The [Lean statement](../ShapeAnalysis/Applications/Pentagon.lean) is closed. Its proof checks the domain, trial functions, exterior comparison, integrations and inertia. All decimals here denote exact rationals.

```lean
theorem laplacian_bounds :
    eigenvalue 1 ∈ Set.Ioo 2.963671 2.963788 ∧
    eigenvalue 2 ∈ Set.Ioo 6.621099 6.625305
```

## 2. An interval count from fluxes

For $f_i\in H^1_0(\Omega)$ let $\sigma_i\in L^2(\Omega;\mathbb R^2)$ satisfy
$\langle\sigma_i,\nabla w\rangle=\langle f_i,w\rangle$ for every $w\in H^1_0(\Omega)$. All inner products below are in $L^2$. Define

```math
E_{ij}=\langle\nabla f_i,\nabla f_j\rangle,\quad
M_{ij}=\langle f_i,f_j\rangle,\quad
S_{ij}=\langle\sigma_i,\sigma_j\rangle,\qquad
Q(a,b)=E-(a+b)M+abS.
```

**Lemma 2** ([`flux_count`](../ShapeAnalysis/Certificates/FluxInertia.lean#L62)). For $0\le a\lt b$ the negative index of $Q$ is a lower bound for the number of levels in the open interval,

```math
n_-(Q(a,b))\le N_{<}(b)-N_{\le}(a).
```

**Proof.** For coefficients $c$, let $f=\sum c_i f_i$ and $\sigma=\sum c_i\sigma_i$. Suppose $f$ has zero projection on the spectral band $(a,b)$. Split $f=u+v$ into its components at levels at most $a$ and at least $b$. These are orthogonal for both mass and energy. In particular $\langle\sigma,\nabla u\rangle=\Vert u\Vert^2$ and $\langle\sigma,\nabla v\rangle=\Vert v\Vert^2$. For $a\gt 0$ expansion of a square gives

```math
\begin{aligned}
ab\,c^\top Qc
&=\|ab\sigma-b\nabla u-a\nabla v\|^2\\{}
&\quad+b(b-a)(a\|u\|^2-\|\nabla u\|^2)\\{}
&\quad+a(b-a)(\|\nabla v\|^2-b\|v\|^2)\ge0.
\end{aligned}
```

For $a=0$ positivity of the Dirichlet spectrum forces $u=0$, so $c^\top Qc=\Vert \nabla v\Vert^2-b\Vert v\Vert^2\ge0$. Thus projection onto the band is injective on any strictly negative coefficient subspace. The [dimension argument](../ShapeAnalysis/Spectrum/Temple.lean#L63) proves the lemma. $\square$

## 3. Proof of Theorem 1

**Exterior comparison.** The triangle $T=\lbrace X,Y\gt 0,\ X+Y\lt 4\rbrace$ contains $\Omega$. An [independent proof on the parent](../ShapeAnalysis/Applications/Pentagon/Parent.lean) and [domain monotonicity](../ShapeAnalysis/Applications/Pentagon/Domain.lean#L62) give $\lambda_3(\Omega)\ge\lambda_3(T)\gt 7.3$. Thus $N_{\lt }(7.3)\le2$.

**Trials.** The [polynomial verifier](../ShapeAnalysis/Applications/Pentagon/Polynomials.lean) checks the following identities for two polynomials $q_i$ of degree at most $13$ and fluxes of degree at most $19$,

```math
f_i=XY(4-X-Y)(3-X)(3-Y)q_i,\quad
g_i=-16\Delta f_i,\quad -\operatorname{div}\sigma_i=f_i.
```

The five factors enforce the boundary condition. [Integration by parts and density](../ShapeAnalysis/Applications/Pentagon/Fields.lean) give the weak flux identity and $16E_{ij}=\langle g_i,f_j\rangle$. The oblique coordinates have unit Jacobian, so the [moments](../ShapeAnalysis/Applications/Pentagon/Moments.lean) are

```math
\int_\Omega X^iY^j\,dx\,dy=
\frac1{i+1}\left(\frac{3^{i+1}}{j+1}+
\int_1^3(4-y)^{i+1}y^j\,dy\right).
```

[Integer sums](../ShapeAnalysis/Applications/Pentagon/Integration.lean) evaluate the three Gram matrices after clearing denominators. The [certificate](../ShapeAnalysis/Applications/Pentagon/Data.lean) stores polynomial coefficients, moment data and rational factorizations. The checker uses [Intval2Lean](https://github.com/ryendo/Intval2Lean) through [`LDL.inertia`](../ShapeAnalysis/Certificates/LDL.lean) to count negative directions of the positive multiple $16\cdot40!\thinspace Q$.

**Ranks.** For each row of the table let $\ell_k,r_k$ denote its endpoints. The [checked counts](../ShapeAnalysis/Applications/Pentagon/Count.lean) give the following lower bounds.

| $k$ | $\ell_k$ | $r_k$ | $n_-(Q(\ell_k,7.3))\ge$ | $n_-(Q(0,r_k))\ge$ |
|---|---|---|---|---|
| 1 | 2.963671 | 2.963788 | 2 | 1 |
| 2 | 6.621099 | 6.625305 | 1 | 2 |

Lemma 2 now yields $N_{\le}(\ell_k)\le 2-(3-k)=k-1$ and $N_{\lt }(r_k)\ge k$. The [rank theorem](../ShapeAnalysis/Certificates/ResidualIndex.lean) gives $\ell_k\lt \lambda_k\lt r_k$. $\square$

## 4. A second example using strong residuals

For the [scalene triangle](scalene.md) with vertices $(0,0),(2,0),(0.001,2.01)$ the [residual method](cluster.md) uses two degree-16 trials and $g_i=-\Delta f_i$. Each matrix entry is $\langle g_i-af_i,g_j-bf_j\rangle$. In an orthonormal eigenbasis the coefficient at level $\lambda$ is weighted by $(\lambda-a)(\lambda-b)$, negative precisely on $(a,b)$. The same rank argument gives

```math
\begin{aligned}
12.273945473093 &< \lambda_1 < 12.273945474019,\\{}
24.551219568079 &< \lambda_2 < 24.551219569004.
\end{aligned}
```

Both widths are below $10^{-9}$ for this triangle. The pentagon bounds in Theorem 1 have widths $0.000117$ and $0.004206$.

## Verification

```sh
lake build ShapeAnalysis.Applications.Pentagon ShapeAnalysis.Applications.ScaleneTriangle
```

The build uses the committed proofs. For independent regeneration with Julia see [the certificate guide](certification.md).
