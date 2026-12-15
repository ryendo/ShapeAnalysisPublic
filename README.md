# ShapeAnalysis (Beta)

**Beta · main** · [License and required citation](#license-and-required-citation) · The Lean API and generated certificate formats may change.

ShapeAnalysis is a Lean 4 library for shape optimization, inverse problems and spectral geometry. It uses **[Intval2Lean](https://github.com/ryendo/Intval2Lean)** to certify [matrix inertia](vendor/intval2lean/Intval2Lean/IndexedSpectrum.lean) and turn finite element computations into verified eigenvalue bounds.

## Quick start

ShapeAnalysis uses [Lean 4.33.1](lean-toolchain) and [mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/v4.33.1), pinned to [`0df444a360`](lake-manifest.json). The repository includes [SpecGeo](SpecGeo), the [Intval2Lean modules](vendor/intval2lean) and the numerical certificates. Use the current `main` branch for the standalone build. With Elan installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean -j1 -DautoImplicit=false ShapeAnalysis/Applications/Pentagon/Matrix.lean
```

This checks the [second Ritz value](#a-three-node-mesh) on a three-node mesh. To check the [true Dirichlet eigenvalues](#what-follows-for-the-laplacian), run `lake build ShapeAnalysis.Applications.Pentagon`. All proof data are included. Julia 1.10 is needed only for [regeneration](docs/certification.md).

## What can ShapeAnalysis do?

- **[Bound eigenvalues on polygonal domains](docs/polygon.md).** Derive two-sided bounds from a conforming finite element space and a proved projection estimate.
- **[Enclose several eigenvalues at once](docs/enclosures.md).** Certify the first two Dirichlet levels on a pentagon and obtain widths below $10^{-9}$ on a [scalene triangle](docs/scalene.md).
- **[Prove that an eigenvalue is simple](docs/simplicity.md).** Separate the second Dirichlet eigenvalue from both neighbors on every non-equilateral triangle.
- **[Track changes in the spectrum](docs/affine-variation.md).** Estimate the change of an isolated level under stretch and shear, with a quadratic remainder.
- **[Optimize a shape](docs/right-minimum.md).** Prove that a fixed-area family of right triangles attains its minimum first Dirichlet eigenvalue.
- **[Recover geometric information](docs/rectangles.md).** Determine the side lengths of a rectangle from area and perimeter, up to exchange.

The [semantic guide](docs/semantics.md) pairs mathematical definitions with Lean declarations and their hypotheses. See the [library map](#library-map) for other applications.

## Eigenvalue bounds on polygonal domains

Let $\Omega$ be the [interior of the asymmetric pentagon](ShapeAnalysis/Applications/Pentagon/Domain.lean#L16-L60) with vertices $(0,0)$, $(3,0)$, $(13/4,1)$, $(7/4,3)$ and $(3/4,3)$. We seek the Dirichlet eigenvalues in nondecreasing order, counting multiplicities.

```math
-\Delta u=\lambda u\quad\text{in }\Omega,\qquad
u=0\quad\text{on }\partial\Omega,\qquad
u\in H^1_0(\Omega)\setminus\{0\}.
```

<p align="center">
  <img src="docs/figures/pentagon-mesh.svg" width="410" alt="Asymmetric pentagon divided into fourteen triangles. The three numbered interior nodes determine the matrix order. All ten boundary values vanish.">
</p>

### A three-node mesh

The [conforming finite element space](docs/polygon.md) on the 14 triangles of $\mathcal T_h$ is

```math
V_h=\bigl\{v\in C(\overline\Omega)\mid v|_{\partial\Omega}=0,\;
v|_K\in\mathbb P_1(K)\ \text{for every }K\in\mathcal T_h\bigr\}
\subset H^1_0(\Omega).
```

Let $\phi_i\in V_h$ satisfy $\phi_i(p_j)=\delta_{ij}$ at the numbered nodes. Testing $u_h=\sum_{j=1}^3 c_j\phi_j$ against each $\phi_i$ gives $Ac=\mu Bc$, $c\ne0$. We divide both forms by the area $8$ of the [parent triangle](ShapeAnalysis/Applications/Pentagon/Mesh.lean), which leaves the eigenvalues unchanged.

```math
A_{ij}=\frac18\int_\Omega\nabla\phi_i\cdot\nabla\phi_j\,dx,\qquad
B_{ij}=\frac18\int_\Omega\phi_i\phi_j\,dx
\qquad(1\le i,j\le 3).
```

[Lean verifies each entry](ShapeAnalysis/Applications/Pentagon/Projection.lean#L12-L16) in the order shown.

```math
A=\frac{1}{128}\begin{pmatrix}58&-13&-12\\{}-13&58&-4\\{}-12&-4&58\end{pmatrix},
\qquad B=\frac1{96}\begin{pmatrix}6&1&1\\1&6&1\\1&1&6\end{pmatrix}.
```

The [generated certificate](ShapeAnalysis/Applications/Pentagon/Matrix.lean) uses [Intval2Lean’s inertia theorem](vendor/intval2lean/Intval2Lean/IndexedSpectrum.lean#L106) to enclose the second root of $\det(A-\mu B)=0$.

```math
\frac{9748091}{1048576}\le\mu_2\le\frac{2437023}{262144}.
```

**Generated Lean theorem and proof term**

Here `T` is the parent triangle, `E` orders the three nodes, `i := 1` selects the second eigenvalue and `b` is the interval $[\ell,r]$ above. The [checker](ShapeAnalysis/Certificates/MatrixBounds.lean) verifies that $B$ is positive definite and that $A-\ell B$ and $rB-A$ each have one negative pivot.

```lean
theorem checked :
    Indexed.RankedEigenvalue (Quad.realFactor (T.stiffness E))
      (Quad.realFactor (RatTriangle.mass E)) i b :=
  matrixBounds (T.stiffness E) (RatTriangle.mass E) i b D L U
    (fun j k => (entries j k).1) (fun j k => (entries j k).2.1) (by decide +kernel)
    (fun j k => (entries j k).2.2.1) (fun j k => (entries j k).2.2.2)
    (by decide +kernel) (by decide +kernel)
```

The [axiom audit](docs/certification.md#matrix-proof-term-and-axioms) reports only `propext`, `Classical.choice` and `Quot.sound`.

### Bounds from the finite element space

**All bounds in this example are unconditional.** For $1\le k\le3$, the [min–max principle](ShapeAnalysis/Spectrum/SpecGeo.lean) gives the upper bound.

```math
\lambda_k(\Omega)=\min_{\substack{S\subset H^1_0(\Omega)\\ \dim S=k}}
\max_{0\ne v\in S}R(v)
\le\min_{\substack{S\subset V_h\\ \dim S=k}}
\max_{0\ne v\in S}R(v)=\mu_k,\quad
R(v)=\frac{\int_\Omega|\nabla v|^2}{\int_\Omega|v|^2}.
```

Let $P_h$ be the energy projection onto $V_h$. Domain comparison gives $\lambda_1(\Omega)\ge2.9$. Applying the Poincaré inequality to $v-P_hv$, [Lean proves](ShapeAnalysis/Applications/Pentagon/Projection.lean#L29-L43)

```math
\|v-P_hv\|_{L^2(\Omega)}
\le\frac{1}{\sqrt{2.9}}\,\|\nabla(v-P_hv)\|_{L^2(\Omega)}
\qquad(v\in H^1_0(\Omega)).
```

[Liu, *Appl. Math. Comput.* **267** (2015), Thm. 2.1](https://doi.org/10.1016/j.amc.2015.03.048) then gives the [two-sided bounds](ShapeAnalysis/Applications/Pentagon/Projection.lean#L45)

```math
\frac{\mu_k}{1+\mu_k/2.9}\le\lambda_k(\Omega)\le\mu_k
\qquad(1\le k\le3).
```

For [every nondegenerate triangle at every uniform refinement depth](ShapeAnalysis/Certificates/TriangleProjection.lean), Lean also derives a mesh-dependent constant from the geometry. For polygonal error estimates see [Liu and Oishi, *SIAM J. Numer. Anal.* **51** (2013), Thm. 3.3](https://doi.org/10.1137/120878446).

### What follows for the Laplacian?

**These are unconditional bounds on the true Dirichlet eigenvalues of the same pentagon.** [**Intval2Lean**](https://github.com/ryendo/Intval2Lean) certifies the inertia of [flux matrices](docs/enclosures.md) built from two degree-18 trial polynomials.

```math
\begin{aligned}
2.963671 &< \lambda_1(\Omega) < 2.963788,\\{}
6.621099 &< \lambda_2(\Omega) < 6.625305.
\end{aligned}
```

The [verified Lean theorem](ShapeAnalysis/Applications/Pentagon.lean) has no input hypotheses. [`eigenvalue`](ShapeAnalysis/Applications/Pentagon/Domain.lean#L60) is the continuous variational level. `Set.Ioo` denotes an open interval.

```lean
theorem laplacian_bounds :
    eigenvalue 1 ∈ Set.Ioo 2.963671 2.963788 ∧
    eigenvalue 2 ∈ Set.Ioo 6.621099 6.625305
```

The [proof data](ShapeAnalysis/Applications/Pentagon/Data.lean) and [exterior comparison](ShapeAnalysis/Applications/Pentagon/Parent.lean) are included in `lake build ShapeAnalysis.Applications.Pentagon`.

## The second eigenvalue of a triangle

**Theorem.** For every nondegenerate, non-equilateral planar triangle $T$, the second Dirichlet eigenvalue is simple. Writing $E_2(T)$ for its real eigenspace, we have [two equivalent formulations](ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Spectrum.lean#L18).

| Mathematical statement | [Lean proposition](ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Spectrum.lean#L10-L18) |
|---|---|
| $\dim_{\mathbb R} E_2(T)=1$ | `Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) (eigenvalue T 2)) = 1` |
| $\lambda_1(T)\lt\lambda_2(T)\lt\lambda_3(T)$ | `eigenvalue T 1 < eigenvalue T 2 ∧ eigenvalue T 2 < eigenvalue T 3` |

R. Endo and X. Liu, *The second Dirichlet eigenvalue is simple on every non-equilateral triangle*

- [Part I. Nearly degenerate triangles](https://doi.org/10.1016/j.jde.2025.113629), *Journal of Differential Equations* **447** (2025), 113629.
- [Part II. Nearly equilateral triangles](https://doi.org/10.1007/s00211-026-01539-1), *Numerische Mathematik* **158** (2026), 1015–1047.

The [proof is optimized for Lean](ShapeAnalysis/Applications/TriangleSimplicity). It uses affine interpolation to reduce the intermediate range of triangle shapes to [five exact matrix tests](ShapeAnalysis/Applications/TriangleSimplicity/docs/Moments.md).

<details>
<summary>Lean theorem and proof term</summary>

```lean
import TriangleSimplicity.MomentCertified

open ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry
namespace TriangleSimplicity

theorem second_dirichlet_eigenvalue_is_simple (T : Triangle) (h : ¬ T.Equilateral) :
    Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) (eigenvalue T 2)) = 1 :=
  Moments.main Moments.pentagon T h

#print axioms second_dirichlet_eigenvalue_is_simple
end TriangleSimplicity
```

</details>

## A direct bound for the continuous problem

For the triangle with vertices $(2,0)$, $(1/8,2)$ and $(0,0)$, a [degree-eight polynomial](Tests/Temple.lean) gives the strict bounds

```math
12.126319833307<\lambda_1(T)<12.132399570677\,.
```

After the [continuous spectrum setup](docs/integration.md#continuous-spectrum), run

```sh
scripts/certify-triangle.sh --temple 8 1 2 0 0.125 2 0 0 > Temple.lean
cmp Tests/Temple.lean Temple.lean
```

Take the barycentric coordinates $w_0,w_1,w_2$ in the displayed vertex order. Write $X=3w_0$, $Y=3w_1$ and $f=1024\thinspace XY(3-X-Y)q(X,Y)$. The three linear factors make $f$ vanish on every edge. Lean checks the [weak equation](ShapeAnalysis/Numerics/FEM/PolynomialLoad.lean) with $g=-\Delta f$ and the exact moments needed to evaluate

```math
J(a,b)=\int_T(g-af)(g-bf)\,.
```

For $a\lt b$, a negative value of $J(a,b)$ forces an eigenvalue in $(a,b)$ by the [spectral inclusion theorem](ShapeAnalysis/Spectrum/Temple.lean). Let $\ell,u$ be the displayed decimal endpoints. An [affine comparison](ShapeAnalysis/Certificates/AffineTriangle.lean) supplies $\ell\lt b\le\lambda_2(T)$. The two tests have distinct roles.

* $J(\ell,b)\lt0$ puts an eigenvalue below $\lambda_2$ and above $\ell$. It must be $\lambda_1$.
* $J(0,u)\lt0$ puts some eigenvalue below $u$, hence $\lambda_1\lt u$.

## Further eigenvalue examples

The [certification guide](docs/certification.md) gives the inputs and resource limits. These examples use the bundled SpecGeo.

| Method | What it proves |
|---|---|
| [Scalene triangle](docs/scalene.md) | Two degree-16 trials enclose the [first two levels](ShapeAnalysis/Applications/ScaleneTriangle.lean) within $10^{-9}$. |
| [Affine comparison](Tests/Affine.lean) | On the triangle of the degree-eight example, $60.2662\le\lambda_7\le68.2893$ after outward rounding. |
| [Polynomial residuals](docs/temple.md) | On a right triangle of legs $2$ and $2.01$, [three strict enclosures](Tests/Ratios.lean) each have width below $10^{-6}$. |
| [Simultaneous enclosures](docs/cluster.md) | A single exterior comparison suffices for a group of levels. [The example](Tests/Cluster.lean) proves three positive gaps even when each vertex moves by at most $0.001$. |
| [Mesh error bounds](docs/p1-convergence.md) | A [projection estimate](ShapeAnalysis/Certificates/TriangleRate.lean) bounds the inverse operator error and the error in every represented reciprocal eigenvalue. |

```sh
scripts/certify-triangle.sh --affine 7 2 0 0.125 2 0 0 > Affine.lean
scripts/certify-triangle.sh --ratios 16 2 0 0 2.01 0 0 > Ratios.lean
scripts/certify-triangle.sh --cluster --radius 0.001 12 3 2 0 0.7 1.875 0 0 > Cluster.lean
scripts/certify-triangle.sh --accuracy 2 6 0 0 3/2 0 0.25 2 > Accuracy.lean
```

## Library map

Use `import ShapeAnalysis` for the [basic interfaces](ShapeAnalysis.lean), `import ShapeAnalysisCore` for the [default build](ShapeAnalysisCore.lean) and `import ShapeAnalysisAll` for the [extended build](ShapeAnalysisAll.lean). The [simplicity application](ShapeAnalysis/Applications/TriangleSimplicity) has its own target.

| Directory | Contents |
|---|---|
| [Geometry](ShapeAnalysis/Geometry) | Triangular and polyhedral regions, support functions, Hausdorff stability and deformations |
| [Analysis](ShapeAnalysis/Analysis) | Sobolev spaces, capacity, convergence, Poisson and two-phase problems |
| [Spectrum](ShapeAnalysis/Spectrum) | Dirichlet, Neumann, Robin, Steklov and mixed levels, spectral windows and partitions |
| [Schrödinger operators](ShapeAnalysis/Schrodinger) | Coulomb estimates, eigenpairs, molecular equilibria, level crossings and spin systems |
| [Variation](ShapeAnalysis/Variation) | Affine derivatives of isolated levels, material derivatives, cluster splitting and second variation |
| [Optimization](ShapeAnalysis/Optimization) | Existence, quantitative stability, ratio extrema and rearrangement criteria |
| [Inverse](ShapeAnalysis/Inverse) | Conditional recovery estimates, validated reconstruction, noisy observations and inclusion tests |
| [Numerics](ShapeAnalysis/Numerics) | Adaptive partitions, P1 assembly, local elements, Ritz projections and fluxes |
| [Certificates](ShapeAnalysis/Certificates) | Branch and bound, sparse LDL, dual bounds and generated triangle proofs |
| [Applications](ShapeAnalysis/Applications) | Triangle simplicity, rectangles, right triangles and reference elements |

See the [semantic guide](docs/semantics.md), [coverage and remaining problems](docs/status.md), [design notes](docs/design.md) and the generated [API index](docs/api.md).

### Other applications

- [Coulomb systems](docs/schrodinger.md) gives an exact hydrogen ground state, binding for an axisymmetric molecular ion, and existence of a minimizing water geometry under a bond length cap. The global water angle bound requires additional estimates.
- [Water shape optimization](docs/water-optimization.md) gives two-sided bounds for the interacting ten-electron problem, a small-angle exclusion, necessary force inequalities and a conditional spectral test at 104 and 105 degrees.
- [The water bond angle](docs/water-angle.md) derives the unique spectroscopic angle from corrected rotational constants and compares it with minima of fitted electronic energies.
- [Rectangles](ShapeAnalysis/Applications/Rectangles.lean) proves that the square minimizes perimeter at unit area and that area and perimeter determine the two positive side lengths up to exchange.
- [Right triangles](ShapeAnalysis/Applications/RightTriangles) gives existence of a minimizer at fixed area in the two-leg scaling family. [The reference example](docs/sine-spectrum.md) determines all Dirichlet eigenvalues with multiplicities for the right isosceles triangle of leg length three.

### Explore the API

```lean
import ShapeAnalysis

open ShapeAnalysis
#check MinimizesUpTo
#check ClassifiesOn.eq_iff
#check minimizesUpTo_of_cover
#check identifiesOn_of_cover
#check inverse_bound
#check minimize_of_radial
#check Triangle.area_normalize
#check eigenbranch_hasDerivAt
#eval SineCount.radiusSq 1025
#eval FEM.Lattice.dofs 3
```

The two evaluations return `2722` and `21`. See the [build guide](docs/integration.md) for dependencies, checks and the connection between matrix ranks and continuous levels.

## License and required citation

Copyright © 2026 Ryoki Endo. The [ShapeAnalysis License 1.0](LICENSE) **requires citation** when you publish or present results obtained or verified with ShapeAnalysis, including generated proofs, certificates and figures. For this development version, include the commit from `git rev-parse HEAD`.

> Ryoki Endo (2026). *ShapeAnalysis* (beta, commit `<revision>`) [Software]. [GitHub](https://github.com/ryendo/ShapeAnalysisPublic).

Use [CITATION.cff](CITATION.cff) or GitHub’s **Cite this repository** for BibTeX and APA. The bundled [Intval2Lean](https://github.com/ryendo/Intval2Lean) sources retain their [Apache License 2.0](vendor/intval2lean/LICENSE).
