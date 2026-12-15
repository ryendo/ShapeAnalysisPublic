# A three-dimensional quartic space

For the [reference triangle](sine-spectrum.md), write $\lambda_k$ for the continuous Dirichlet levels and $\mu_k$ for the Ritz values of the quartic space. [Quartic.ranked_error](../ShapeAnalysis/Applications/ReferenceTriangle/QuarticAccuracy.lean) verifies the relative error for each ordered root.

| $k$ | Closed interval for $\mu_k$ | Exact $\lambda_k$ | Open interval for $\mu_k/\lambda_k-1$ |
|---|---|---|---|
| 1 | $[5.8898990,5.8898991]$ | $5\pi^2/9$ | $(0.074,0.075)$ |
| 2 | $[40/3,40/3]$ | $10\pi^2/9$ | $(0.215,0.216)$ |
| 3 | $[18.1101009,18.1101010]$ | $13\pi^2/9$ | $(0.270,0.271)$ |

## Conformity and assembly

Let $a=1+x_0$, $b=1+x_1$, $c=3-a-b$, so $a,b,c\gt0$ inside the domain. Set $p=abc$. The basis is

```math
p,\qquad p(a-b),\qquad p(a+b-2).
```

[Bubble](../ShapeAnalysis/Numerics/FEM/Bubble.lean) realizes the products $pq$ and their gradients in the zero-trace graph. [SimplexMoments](../ShapeAnalysis/Numerics/FEM/SimplexMoments.lean) proves the exact identity for natural $i,j$

```math
\int_T a^i b^j\,dx=\frac{3^{i+j+2}i!\,j!}{(i+j+2)!}.
```

[QuarticForms](../ShapeAnalysis/Numerics/FEM/QuarticForms.lean) evaluates the forms. [Quartic](../ShapeAnalysis/Numerics/FEM/Quartic.lean) identifies $\Vert\nabla u_v\Vert_2^2=v^\top A v$ and $\Vert u_v\Vert_2^2=v^\top B v$ for every vector $v$, where

```math
A=\begin{pmatrix}
81/10 & 0 & 81/70\\{}
0 & 729/70 & 0\\{}
81/70 & 0 & 162/35
\end{pmatrix},\qquad
B=\operatorname{diag}(729/560,2187/2800,729/2800).
```

## Ordering and endpoints

[QuarticBounds](../ShapeAnalysis/Numerics/FEM/QuarticBounds.lean) computes the negative indices of $A-lB$ and $uB-A$ by congruence. The counts are $k-1$ and $3-k$ for the displayed box $[l,u]$. The endpoints can be singular, as at $40/3$. `Verified.ordinal` converts the zero-based `Fin 3` index to the positive rank.

For $\alpha=\pi a/3$ and $\beta=\pi b/3$, the [positive mode](../ShapeAnalysis/Numerics/FEM/ReferenceMode.lean)
$w=\sin\alpha\sin\beta\thinspace(\cos\alpha+\cos\beta)$ satisfies $-\Delta w=(5\pi^2/9)w$. [PositiveMode](../ShapeAnalysis/Spectrum/PositiveMode.lean) identifies the first level. The full spectrum gives the other two continuous values.

## Normalized trial function

The coefficients $(8,0,-3)$ give squared mass $34263/400$ and energy $17658/35$. The [normalized trial](../ShapeAnalysis/Applications/ReferenceTriangle/QuarticAccuracy.lean)

```math
x=\frac{abc\,\{8-3(a+b-2)\}}{\sqrt{34263/400}}
```

has $\Vert x\Vert_2=1$ and $\Vert\nabla x\Vert_2^2=17440/2961$. Using $5.483$ and $10.96$ as lower bounds on the first two levels, [groundState_error](../ShapeAnalysis/Spectrum/Gap.lean) gives a normalized, suitably oriented ground state $w$ with

```math
\|w-x\|_2^2<0.149,\qquad \|\nabla(w-x)\|_2^2<1.283.
```

## Projection and shape families

[Hypercircle](../ShapeAnalysis/Certificates/Hypercircle.lean) combines a squared load approximation constant $H$ and a squared flux defect constant $K$. If $H\le A_0 h^2$ and $K\le B_0 h^2$ with the required signs, `mesh_error` gives the projection constant $h\sqrt{A_0+B_0}$. The resulting corrected lower bound is $l/(1+l(H+K))$. See [the reconstruction argument](refinement.md) for the hypotheses.

[RightSpectrum](../ShapeAnalysis/Applications/RightTriangles/RightSpectrum.lean) proves $\lambda_3(T_t)+1/5\le\lambda_1(T_s)$ for $s\in[1,6/5]^2$ and $t\in[9/4,3]^2$. The two widths $3s_i$ yield

```math
\frac{\pi^2}{9}(s_0^{-2}+s_1^{-2})\le\lambda_1(T_s).
```

Under $s_0s_1=1$, each minimizer satisfies $s_0^2+s_1^2\le5$, hence $(5-\sqrt{21})/2\le s_i^2\le(5+\sqrt{21})/2$.

## Example

```lean
import ShapeAnalysis.Applications.RightTriangles.RightSpectrum
import ShapeAnalysis.Certificates.Hypercircle
open ShapeAnalysis ShapeAnalysis.FEM
#check Reference.Sine.exact_first
#check Reference.Quartic.ranked
#check Reference.Quartic.second
#check RightTriangles.cross_gap
#check Verified.Conforming.Reconstruction.enclosure
```

[Tests/Quartic.lean](../Tests/Quartic.lean) includes `second_from_reconstruction`. Run the [integration checks](integration.md) to verify it.
