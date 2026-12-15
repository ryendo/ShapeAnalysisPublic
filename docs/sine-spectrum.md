# Dirichlet spectrum of the reference triangle

Let $T$ be the open triangle with vertices $(2,-1),(-1,2),(-1,-1)$. Count the Dirichlet levels starting at one, with multiplicity. [Sine.exact_level](../ShapeAnalysis/Applications/ReferenceTriangle/SineSpectrum.lean) proves, for every positive $k$,

```math
\begin{aligned}
C(N)&=\#\{(m,n)\in\mathbb N^2\mid 0<n<m,\ m^2+n^2\le N\},\\{}
N_k&=\min\{N\in\mathbb N\mid C(N)\ge k\},\\{}
\lambda_k(T)&=\frac{\pi^2}{9}N_k.
\end{aligned}
```

Equivalently, $\lambda_k(T)=N\pi^2/9$ if and only if $C(N-1)\lt k\le C(N)$ with natural subtraction. The right condition also excludes $N=0$ since $C(0)=0$.

| $N$ | $C(N-1)$ | $C(N)$ | Ranks |
|---|---:|---:|---|
| 5 | 0 | 1 | 1 |
| 10 | 1 | 2 | 2 |
| 13 | 2 | 3 | 3 |
| 17 | 3 | 4 | 4 |
| 65 | 18 | 20 | 19, 20 |
| 2722 | 1024 | 1025 | 1025 |

[SineCount](../ShapeAnalysis/Spectrum/SineCount.lean) sums $\min\lbrace\max(m-1,0),\lfloor\sqrt{N-m^2}\rfloor\rbrace$ over $0\le m\le\lfloor\sqrt N\rfloor$. The pairs $(2,1),\ldots,(k+1,1)$ give the search bound $N_k\le(k+1)^2+1$.

## Weak eigenfunctions

Use $u=\pi(1+x_0)/3$ and $v=\pi-\pi(1+x_1)/3$, so $0\lt u\lt v\lt\pi$. Define

```math
U_{mn}=\sin(mu)\sin(nv)-\sin(nu)\sin(mv).
```

The modes vanish on all three sides. The [factorization](../ShapeAnalysis/Applications/ReferenceTriangle/SinePairs.lean) writes $U_{mn}=p q_{mn}$ with $p=\sin u\sin v\thinspace(\cos u-\cos v)$. The sine recurrence extracts $\sin u$ and $\sin v$. Antisymmetry supplies the difference of cosines. [Bubble.realization](../ShapeAnalysis/Numerics/FEM/Bubble.lean) puts the product in $H^1_0(T)$. [Sine.solution](../ShapeAnalysis/Applications/ReferenceTriangle/SineEquation.lean) proves for every $w\in H^1_0(T)$

```math
(\nabla U_{mn},\nabla w)_{L^2(T)}
=\frac{\pi^2}{9}(m^2+n^2)(U_{mn},w)_{L^2(T)}.
```

## Completeness

[SineAlgebra](../ShapeAnalysis/Applications/ReferenceTriangle/SineAlgebra.lean) shows that the span of the modes on the closed triangle is stable under multiplication by $A=2(\cos u+\cos v)$ and $B=4\cos u\cos v$. The first operation shifts either index by one in either direction. The second shifts both. The two multipliers recover the sum and product of the ordered pair $\cos u\ge\cos v$. Since cosine is strictly decreasing on $[0,\pi]$, they separate points. Stone–Weierstrass gives uniform density of the multiplier algebra.

If $w\in L^2(T)$ is orthogonal to every mode, $U_{21}=2p$ implies $(w,gp)=0$ for every continuous $g$ on the closure. For $\varphi\in C_c^\infty(T)$, the quotient $\varphi/p$ vanishes near the boundary and [extends continuously](../ShapeAnalysis/Analysis/ContinuousData.lean). Thus $(w,\varphi)=0$ and $w=0$. Antisymmetry and vanishing diagonal modes reduce the family to $0\lt n\lt m$ in [Sine.total](../ShapeAnalysis/Applications/ReferenceTriangle/SineTotal.lean).

## Multiplicities

Distinct eigenvalues give orthogonal modes by symmetry of the weak equation. For distinct pairs with $m^2+n^2=i^2+j^2$, assume after exchange that $m\gt i$. Then $m\gt i\gt j\gt n$. [SineShift](../ShapeAnalysis/Applications/ReferenceTriangle/SineShift.lean) uses

```math
(AU_{m-1,n},U_{ij})=(U_{m-1,n},AU_{ij}).
```

On the left only $(U_{mn},U_{ij})$ can survive. On the right the downward shifts subtract $2i-1$ or $2j-1$ from the sum of squares, both smaller than $2m-1$. Hence the right side is zero. Applying the identity to the same pair shows equality of adjacent norms for positive indices off the diagonal. Lower $n$ to one, then $m$ to two. All norms equal $\Vert U_{21}\Vert_2\gt0$. In particular $65=8^2+1^2=7^2+4^2$ yields two orthogonal nonzero modes.

[ModeFamily.count](../ShapeAnalysis/Spectrum/ModeCount.lean) turns completeness and orthogonality into the dimension of each bounded spectral subspace. Counts below and up to an endpoint determine its ranks.

## Right triangles

[RightTriangles.bands](../ShapeAnalysis/Applications/RightTriangles/RightBands.lean) proves
$\lambda_k(T)/b^2\le\lambda_k(T_s)\le\lambda_k(T)/a^2$ when $s_0,s_1\in[a,b]$ with $0\lt a\le b$. Thus the observed ratio $\lambda_k(T)/\lambda_k(T_s)$ lies in $[a^2,b^2]$. If $10b^2\lt13a^2$, then $\lambda_i(T_s)\lt\lambda_{i+1}(T_t)$ for any two shapes in this cell and $i=1,2,3$.

## Example

The count alone is available from `import ShapeAnalysis`. The spectral identity uses the [shared build](integration.md). See also [Tests/Spectrum.lean](../Tests/Spectrum.lean).

```lean
import ShapeAnalysis.Applications.RightTriangles.RightBands
open ShapeAnalysis ShapeAnalysis.FEM Real
#eval SineCount.radiusSq 1025
example : Triangle.eigenvalue Reference.frame.triangle 1025 = 2722 * π^2 / 9 := by
  simpa using (Reference.Sine.exact_iff 1025 2722).mpr (by decide +kernel)
#check Reference.Sine.exact_level
#check Reference.Sine.double_65
#check RightTriangles.inferred_scale
#check RightTriangles.low_gaps
```
