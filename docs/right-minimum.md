# A minimum of the first Dirichlet eigenvalue at fixed area

**Abstract.** The positive leg lengths of a right triangle with prescribed area form a noncompact family. A lower bound from two strips confines the first sublevel of interest to a compact set. We prove attainment and give explicit bounds on both legs of a minimizing triangle.

## 1. The variational problem

Let $T$ be the open triangle with vertices $(-1,-1),(2,-1),(-1,2)$. For $s=(s_0,s_1)\in(0,\infty)^2$ let $T_s=\operatorname{diag}(s_0,s_1)T$. Its legs have lengths $3s_0$ and $3s_1$. By the [area formula](../ShapeAnalysis/Optimization/FixedArea.lean),

```math
|T_s|=\frac92 s_0s_1,\qquad
F=\{s:s_0s_1=1\},\qquad
J(s)=\lambda_1(T_s)=
\min_{0\ne u\in H_0^1(T_s)}\frac{\int_{T_s}|\nabla u|^2}{\int_{T_s}u^2}.
```

**Theorem 1.** There is $s^{\ast}\in F$ with $J(s^{\ast})=\inf_{s\in F}J(s)$ and $1/3\lt s_i^{\ast}\lt 3$ for both $i$. In particular each leg of this minimizer has length strictly between $1$ and $9$.

[Lean statement](../ShapeAnalysis/Optimization/RightMinimum.lean#L83) in `ShapeAnalysis.FEM.RightTriangles`

```lean
theorem exists_minimizer :
    ∃ s ∈ fixed, IsMinOn first fixed s ∧ ∀ i, (s i).val ∈ Ioo (1/3:ℝ) 3
```

## 2. Proof

**Continuity.** Put $r(t,s)=\max_i(t_i/s_i)$. Pull back a test space on $T_t$ by the map from $T_s$ to $T_t$. The Jacobian cancels in the Rayleigh quotient, and the gradient changes by a diagonal matrix with norm $r(t,s)$. Applying [comparison in both directions](../ShapeAnalysis/Optimization/RightMinimum.lean) gives, for every $k\ge1$,

```math
\frac{\lambda_k(T_s)}{r(t,s)^2}\le \lambda_k(T_t)
\le r(s,t)^2\lambda_k(T_s).
```

Both factors tend to one as $t\to s$. Thus even a multiple level varies continuously.

**Exclusion of thin triangles.** In the strip $-s_i\lt x_i\lt 2s_i$ set $a_i=x_i+s_i$, $b_i=2s_i-x_i$ and $q_i=1/a_i-1/b_i$. Since $a_i+b_i=3s_i$,

```math
-\partial_i q_i-q_i^2=\frac{2}{a_i b_i}\ge\frac{8}{9s_i^2}.
```

Expand the nonnegative integral of $|\partial_i u-q_i u|^2$ for a compactly supported smooth $u$ and integrate by parts. Sum over $i$ and extend the resulting energy inequality by density. The [strip estimate and reference bound](../ShapeAnalysis/Optimization/FixedArea.lean) yield

```math
J(s)\ge\frac89(s_0^{-2}+s_1^{-2}),\qquad J(1,1)\le8.
```

If either $s_i\le1/3$, the first bound is strictly larger than $8$. On $F$, a factor at least $3$ forces the other to be at most $1/3$.

**Attainment.** The compact set $F\cap[1/3,3]^2$ contains $(1,1)$. Continuity gives a minimum there, and the strict exclusion shows both that it is interior relative to $F$ and that it is global. $\square$

The theorem leaves the identity and uniqueness of the minimizer open. See the [semantic guide](semantics.md) for the meaning of the ordered spectrum and [the reference spectrum](sine-spectrum.md) for the case $s=(1,1)$.
