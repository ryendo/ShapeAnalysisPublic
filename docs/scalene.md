# A scalene triangle from the mesh to the Laplacian

Let $T$ be the interior of the scalene triangle with vertices $(0,0)$, $(2,0)$ and $(0.001,2.01)$. Its squared side lengths are $4$, $4.040101$ and $8.036101$. We seek the Dirichlet eigenvalues in nondecreasing order, counting multiplicities.

```math
-\Delta u=\lambda u\quad\text{in }T,\qquad
u=0\quad\text{on }\partial T,\qquad
u\in H^1_0(T)\setminus\{0\}.
```

<p align="center">
  <img src="figures/scalene-mesh.svg" width="360" alt="Scalene triangle subdivided into 16 triangles. The three numbered interior nodes give the matrix order. The twelve boundary values vanish.">
</p>

## A three-node mesh

Two midpoint refinements give a mesh $\mathcal T_h$ of 16 triangles. The [conforming finite element space](p1.md) consists of continuous functions that are affine on each element and vanish on the boundary.

```math
V_h=\bigl\{v\in C(\overline T) \mid v|_{\partial T}=0,\;
v|_K\in\mathbb P_1(K)\ \text{for every }K\in\mathcal T_h\bigr\}
\subset H^1_0(T).
```

Let $p_1,p_2,p_3$ be the numbered interior nodes. Define $\phi_i\in V_h$ by $\phi_i(p_j)=\delta_{ij}$. Testing $u_h=\sum_{j=1}^3 c_j\phi_j$ against each $\phi_i$ gives $Ac=\mu Bc$, $c\ne0$, with the area-normalized stiffness and mass matrices

```math
A_{ij}=\frac{1}{|T|}\int_T\nabla\phi_i\cdot\nabla\phi_j\,dx,\qquad
B_{ij}=\frac{1}{|T|}\int_T\phi_i\phi_j\,dx
\qquad(1\le i,j\le 3).
```

[Lean verifies each entry](../Tests/Scalene.lean) in the order shown in the figure.

```math
A=\frac{1}{8080200}
\begin{pmatrix}
16076202&-4038101&-3998000\\{}
-4038101&16076202&-2000\\{}
-3998000&-2000&16076202
\end{pmatrix},\qquad
B=\frac1{96}\begin{pmatrix}6&1&1\\1&6&1\\1&1&6\end{pmatrix}.
```

The [Lean certificate](../Tests/Matrix.lean) uses [Intval2Lean’s inertia theorem](../vendor/intval2lean/Intval2Lean/IndexedSpectrum.lean#L106) to enclose the second root of $\det(A-\mu B)=0$.

```math
\frac{40060359}{1048576}\le\mu_2\le\frac{5007545}{131072}.
```

**Generated Lean theorem and proof term**

Here `i := 1` selects the second eigenvalue and `b` is the interval $[\ell,r]$ above. The [checker](../ShapeAnalysis/Certificates/MatrixBounds.lean) verifies that $B$ is positive definite and that $A-\ell B$ and $rB-A$ each have one negative pivot.

```lean
theorem checked :
    Indexed.RankedEigenvalue (Quad.realFactor (T.stiffness E))
      (Quad.realFactor (RatTriangle.mass E)) i b :=
  matrixBounds (T.stiffness E) (RatTriangle.mass E) i b D L U
    (fun j k => (entries j k).1) (fun j k => (entries j k).2.1) (by decide +kernel)
    (fun j k => (entries j k).2.2.1) (fun j k => (entries j k).2.2.2)
    (by decide +kernel) (by decide +kernel)
```

The [axiom audit](certification.md#matrix-proof-term-and-axioms) reports only `propext`, `Classical.choice` and `Quot.sound`.

## Bounds from the finite element space

**All bounds for this triangle are unconditional.** Lean proves the projection estimate and the eigenvalue bounds from the vertex coordinates. For $1\le k\le 3$, the [min–max principle](../ShapeAnalysis/Spectrum/SpecGeo.lean) gives the upper bound.

```math
\lambda_k(T)=\min_{\substack{S\subset H^1_0(T)\\ \dim S=k}}
\max_{0\ne v\in S}R(v)
\le \min_{\substack{S\subset V_h\\ \dim S=k}}
\max_{0\ne v\in S}R(v)=\mu_k,\quad
R(v)=\frac{\int_T|\nabla v|^2}{\int_T|v|^2}.
```

Let $P_h$ be the energy projection onto $V_h$. An affine comparison gives $12\le\lambda_1(T)$. Applying the Poincaré inequality to $v-P_hv$, [Lean proves](../ShapeAnalysis/Applications/ScaleneTriangle.lean#L10-L25) that $C_h=1/\sqrt{12}$ is admissible.

```math
\|v-P_hv\|_{L^2(T)}
\le\frac{1}{\sqrt{12}}\,\|\nabla(v-P_hv)\|_{L^2(T)}
\qquad(v\in H^1_0(T)).
```

[Liu, *Appl. Math. Comput.* **267** (2015), Thm. 2.1](https://doi.org/10.1016/j.amc.2015.03.048) then gives the [two-sided bounds](../ShapeAnalysis/Applications/ScaleneTriangle.lean#L28-L35)

```math
\frac{\mu_k}{1+\mu_k/12}\le\lambda_k(T)\le\mu_k
\qquad(1\le k\le 3).
```

For [every nondegenerate triangle and every uniform refinement depth](../ShapeAnalysis/Certificates/TriangleProjection.lean), Lean also derives a mesh-dependent $C_h$ from the geometry. For error estimates on polygons, see [Liu and Oishi, *SIAM J. Numer. Anal.* **51** (2013), Thm. 3.3](https://doi.org/10.1137/120878446).

## What follows for the Laplacian?

**These are unconditional bounds on the true Dirichlet eigenvalues of the domain.** For the same triangle, **[Intval2Lean](https://github.com/ryendo/Intval2Lean)** certifies the inertia of [residual matrices](cluster.md#counting-by-inertia) built from two degree-16 polynomials. This independent proof gives intervals of width below $10^{-9}$.

```math
\begin{aligned}
12.273945473093 &< \lambda_1(T) < 12.273945474019,\\{}
24.551219568079 &< \lambda_2(T) < 24.551219569004.
\end{aligned}
```

In the [verified Lean theorem](../ShapeAnalysis/Applications/ScaleneTriangle.lean#L38-L44), [`T`](../ShapeAnalysis/Applications/ScaleneTriangle/Data.lean#L11-L14) fixes the vertices and `Set.Ioo` denotes an open interval. There are no input hypotheses.

```lean
theorem laplacian_bounds :
    Triangle.eigenvalue T.frame.triangle 1 ∈ Set.Ioo 12.273945473093 12.273945474019 ∧
    Triangle.eigenvalue T.frame.triangle 2 ∈ Set.Ioo 24.551219568079 24.551219569004 := by
  exact ⟨⟨lt_trans (by norm_num [Level1.lo]) Level1.checked.1,
          lt_trans Level1.checked.2 (by norm_num [Level1.hi])⟩,
         ⟨lt_trans (by norm_num [Level2.lo]) Level2.checked.1,
          lt_trans Level2.checked.2 (by norm_num [Level2.hi])⟩⟩
```

Check the theorem directly with `lake build ShapeAnalysis.Applications.ScaleneTriangle`. To reproduce the data with Julia, run

```sh
scripts/certify-triangle.sh --cluster 16 2 2 0 0.001 2.01 0 0 Scalene > Sharp.lean
cmp ShapeAnalysis/Applications/ScaleneTriangle/Data.lean Sharp.lean
```
