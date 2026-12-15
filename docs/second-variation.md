# Splitting and second derivatives of Dirichlet eigenvalues

**Abstract.** On a bounded nonempty open set, an inverse affine deformation gives a quadratic energy on a fixed Sobolev space. We prove one-sided differentiation at every ordered level and construct a differentiable eigenfunction at each simple level. Explicit remainders give certified bounds from finite differences. The two worked examples require no external spectral data.

## 1. The deformation and the weak equation

Fix a real linear map $A$ on $\mathbb R^d$ and put $r=\|A\|$. For $|t|r\lt1$ let

```math
\Omega_t=\{x:(I+tA)x\in\Omega\},\qquad
\mu(t)=\lambda_k(\Omega_t),\qquad \lambda=\mu(0).
```

[`Motion.eigen`](../ShapeAnalysis/Variation/Motion.lean) uses the [ordered weak Dirichlet spectrum](semantics.md), counting multiplicity from one. The inverse map is part of the definition of the path. Its forward velocity is $-Ax$ and its forward acceleration is $2A^2x$. The second derivative depends on that acceleration.

On $V=H^1_0(\Omega)$ write $m(x,y)=\int_\Omega xy$ and $q(x,y)=\int_\Omega\nabla x\cdot\nabla y$. The [transport theorem](../ShapeAnalysis/Analysis/AffineEnergy.lean) gives the same Jacobian factor in both integrals. After cancellation the [moving form](../ShapeAnalysis/Variation/PathForms.lean) is

```math
\begin{aligned}
q_t(x,y)&=q(x,y)+tB(x,y)+t^2 C(x,y),\\
B(x,y)&=\int_\Omega (A^\top\nabla x)\cdot\nabla y+
                      \nabla x\cdot(A^\top\nabla y),\\
C(x,y)&=\int_\Omega (A^\top\nabla x)\cdot(A^\top\nabla y).
\end{aligned}
```

Lean proves [continuity of the numbered levels](../ShapeAnalysis/Variation/Motion.lean) and [existence of a nonzero solution](../ShapeAnalysis/Variation/PathForms.lean) of $q_t(x,v)=\mu(t)m(x,v)$ for every $v\in V$ at each sufficiently small $t$.

## 2. Ordered splitting

Let $E_\lambda$ be the weak eigenspace, $p=N_{\lt}(\lambda)$ and $j=k-p$. Thus $j$ starts at one inside the block. Define the ordered values of the restricted form by

```math
\sigma_j(A)=
\inf_{\substack{S\subset E_\lambda\\ \dim S\ge j}}
\ \sup_{0\ne x\in S}\frac{B(x,x)}{m(x,x)}.
```

**Theorem 1.** The right derivative of $\mu$ at zero is $\sigma_j(A)$ and the left derivative is $-\sigma_j(-A)$. The two-sided derivative exists precisely when these values agree. Equal slopes are possible. A strict difference of slopes separates two levels to first order.

The [Lean statements](../ShapeAnalysis/Variation/Splitting.lean) take only the domain, direction and index. `splitRate` is the infimum of all upper bounds attained on a [test subspace](../ShapeAnalysis/Variation/Compression.lean) of the required dimension.

```lean
theorem splitting (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex) :
    HasDerivWithinAt (eigen Ω A k) (splitRate Ω A k) (Ioi 0) 0
```

```lean
theorem splitting_left (Ω : EuclideanDomain d) (A : Euc d →L[ℝ] Euc d) (k : SpectralIndex) :
    HasDerivWithinAt (eigen Ω A k) (-splitRate Ω (-A) k) (Iio 0) 0
```

**Proof and error bound.** [Spectral discreteness](../ShapeAnalysis/Variation/Block.lean) supplies a lower cutoff $a$ containing all strictly lower modes and a lower bound $b$ on the complementary spectrum above the entire block. Choose $0\lt\kappa\le1$ such that

```math
(1+\kappa)a\le(1-\kappa)\lambda,\qquad
(1+\kappa)\lambda\le(1-\kappa)b.
```

For $6tr\le\kappa$ and $t\gt0$ the change of the gradient inner product has relative bound $\varepsilon=3tr$. For the upper estimate, adjoin the $p$ lower modes to $S$. For the lower estimate, pull back an attained $k$-dimensional trial space, impose orthogonality to those $p$ modes, then project onto $E_\lambda$. The upper gap makes the projection injective on this kernel. The [two comparisons](../ShapeAnalysis/Variation/Compression.lean) absorb the cross terms at a cost of $2\lambda\varepsilon^2/\kappa$. The quadratic term on the block costs at most $t^2 r^2\lambda$. Thus [`splitting_error`](../ShapeAnalysis/Variation/Splitting.lean) gives

```math
\left|\frac{\mu(t)-\lambda}{t}-\sigma_j(A)\right|
\le K_1 t,\qquad K_1=(1+18/\kappa)\lambda r^2.
```

Taking the limit and reversing $A$ proves both claims. $\square$

**Example 1.** Take the equilateral triangle of side one and $A=\operatorname{diag}(1,-1)$. The [second and third levels](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/EquiSpectrum.lean) equal $112\pi^2/9$. In a [mass-orthonormal basis](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Trio.lean) of the doublet, the restricted quadratic form is $65.61(y^2-x^2)$. The [closed proof](../ShapeAnalysis/Applications/EquilateralSplitting.lean) gives the exact slopes

```math
(\lambda'_{2,+},\lambda'_{3,+})=(-65.61,65.61),\qquad
(\lambda'_{2,-},\lambda'_{3,-})=(65.61,-65.61).
```

```lean
theorem doublet :
    level Ω 2 = level Ω 3 ∧
    HasDerivWithinAt (eigen Ω stretch 2) (-65.61) (Ioi 0) 0 ∧
    HasDerivWithinAt (eigen Ω stretch 3) 65.61 (Ioi 0) 0
```

`crossing` proves that neither ordered level is differentiable at zero. With $(a,b,\kappa)=(55,200,1/5)$, `finite_error` bounds the two right secant errors by $11193t$ whenever $0\lt t\le1/30$. In particular the [finite-step gap](../Tests/Variation.lean) is strictly positive on a full interval,

```math
\lambda_3(\Omega_t)-\lambda_2(\Omega_t)\ge 19.29t\quad(0\lt t\le 1/200).
```

## 3. A simple level

**Theorem 2.** Suppose $\dim E_\lambda=1$. There is an eigenfunction branch $z_t$ with $u=z_0$, $m(u,z_t)=1$ and $w=z'_0$ in $V$. With $\alpha=B(u,u)$, the corrector and second derivative satisfy

```math
\begin{aligned}
m(u,w)&=0,\\
(q-\lambda m)(w,v)&=\alpha m(u,v)-B(u,v)\quad(v\in V),\\
\mu'(0)&=\alpha,\qquad
\mu''(0)=2\bigl(C(u,u)+B(w,u)\bigr).
\end{aligned}
```

[`second_branch`](../ShapeAnalysis/Variation/Curvature.lean) constructs $z_t$ and its derivative. [`simple_second`](../ShapeAnalysis/Variation/Simple.lean) derives the isolating window and the error estimate from simplicity alone.

```lean
theorem simple_second (A : Euc d →L[ℝ] Euc d)
    (hs : Module.finrank ℝ (eigenspace Ω k) = 1) :
    ∃ (u w : zeroGraph Ω) (C : ℝ), UnitMode Ω k u ∧ Corrector A k u w ∧
      HasDerivAt (eigen Ω A k) (linearTerm Ω A u u) 0 ∧
      HasDerivAt (deriv (eigen Ω A k)) (curvature A u w) 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), |(eigen Ω A k t - 2*level Ω k + eigen Ω A k (-t))/t^2 -
        curvature A u w| ≤ C*t
```

**Proof.** Write $\|v\|_V^2=m(v,v)+q(v,v)$. Add a rank-one term to the weak equation,

```math
H_t=q_t-\mu(t)m+2\lambda\,m(u,\cdot)\otimes m(u,\cdot).
```

Reflecting all lower modes changes their sign and preserves the graph norm. Testing against the reflected vector yields the [stability estimate](../ShapeAnalysis/Variation/Reduced.lean)
$\|H_0x\|_{V^*}\ge s\|x\|_V$, where $s=\kappa\min(1,\lambda)$. It persists with constant $s/2$ near zero. Every moving eigenvector then has nonzero overlap with $u$. Normalization gives the fixed equation $H_t z_t=2\lambda m(u,\cdot)$.

The [fixed-load argument](../ShapeAnalysis/Variation/Branch.lean) first gives continuity. Differentiating the eigenvalue using the continuous normalized branch gives $\mu'(t)=q'_t(z_t,z_t)/m(z_t,z_t)$. Applying $H_0$ to the difference quotients of $z_t$ now gives a convergent family. The range of $H_0$ is closed and its inverse on that range is bounded. This proves differentiability of $z_t$ at zero. Differentiating the quotient gives the [second derivative](../ShapeAnalysis/Variation/Pencil.lean), including the factor two in the corrector term. $\square$

## 4. Certified second differences

Put $D=(3+6\lambda)r$, $L=D/s$ and $K_2=(2DL^2+3r^2L)(1+\lambda)$. Assume $6|t|r\le\kappa$ and $2D|t|\le s$. The [weak equation estimate](../ShapeAnalysis/Variation/Defect.lean) gives $\|H_t-H_0\|\le D|t|$ and $\|w\|_V\le L\|u\|_V$. The [finite-step argument](../ShapeAnalysis/Variation/Response.lean) gives $\|z_t-u\|_V\le2L|t|\|u\|_V$. Testing against the corrector cancels the terms of degree at most two. The [cubic estimate and its centered consequence](../ShapeAnalysis/Variation/Accuracy.lean) are

```math
\begin{aligned}
\bigl|\mu(t)-\lambda-t\mu'(0)-\tfrac12t^2\mu''(0)\bigr|&\le K_2|t|^3,\\
\left|\frac{\mu(t)-2\lambda+\mu(-t)}{t^2}-\mu''(0)\right|&\le 2K_2t\qquad(t\gt0).
\end{aligned}
```

**Outward rounding.** For certified enclosures $\lambda\in[l,u]$ and $\mu(\pm t)\in[p_\pm,q_\pm]$, [`split_interval`](../ShapeAnalysis/Variation/Splitting.lean) and [`second_interval`](../ShapeAnalysis/Variation/Accuracy.lean) give, under the respective step restrictions,

```math
\begin{aligned}
\frac{p_+-u}{t}-K_1t
&\le\sigma_j(A)\le\frac{q_+-l}{t}+K_1t,\\
\frac{p_+-2u+p_-}{t^2}-2K_2t
&\le\mu''(0)\le\frac{q_+-2l+q_-}{t^2}+2K_2t.
\end{aligned}
```

A smaller step reduces the truncation error but amplifies the widths of the input intervals. In the second line those widths contribute $(q_+-p_++2(u-l)+q_--p_-)/t^2$ to the output width.

**Example 2.** For the [asymmetric pentagon](enclosures.md), the first two certified levels give $(a,b,\kappa)=(0,6,1/3)$ at the first rank. The [pentagon proof](../ShapeAnalysis/Applications/Pentagon/Variation.lean) gives a truncation bound of $1335096t$ for every $\|A\|\le1$ and $0\lt t\le1/126$. At $t=10^{-12}$ the [truncation error](../Tests/Variation.lean) is at most $1.335096\times10^{-6}$, before accounting for any uncertainty in the three levels.

For $A=I$ the domain is $\Omega/(1+t)$ and the proof gives a direct enclosure without finite differencing.

```lean
theorem dilation_curvature :
    HasDerivAt (deriv (eigen Ω (ContinuousLinearMap.id ℝ _) 1)) (2*level Ω 1) 0 ∧
    deriv (deriv (eigen Ω (ContinuousLinearMap.id ℝ _) 1)) 0 ∈ Ioo 5.927342 5.927576
```

## 5. Verification

With the [pinned toolchain and mathlib](integration.md), run the following from the repository root. The [audit](../Tests/Variation.lean) checks the transitive axiom dependencies of the general estimates and both applications.

```sh
lake build ShapeAnalysis.Applications.EquilateralSplitting ShapeAnalysis.Applications.Pentagon.Variation
lake env lean -j1 -DautoImplicit=false Tests/Variation.lean
```
