# ShapeAnalysis (Beta)

**v0.1.0-beta.1** · The Lean API and generated certificate formats may change.

ShapeAnalysis is a Lean 4 library for shape optimization, inverse problems and spectral geometry. It uses **[Intval2Lean](https://github.com/ryendo/Intval2Lean)** to certify [matrix inertia](vendor/intval2lean/Intval2Lean/IndexedSpectrum.lean) and turn finite element computations into verified eigenvalue bounds.

## Quick start

With [Lean 4.33.1](lean-toolchain) installed through Elan, check the [first certificate](Tests/Matrix.lean) from the repository root. The default build includes the required [Intval2Lean modules](vendor/intval2lean).

```sh
lake exe cache get
lake build
lake env lean -j1 -DautoImplicit=false Tests/Matrix.lean
```

This proves that the second eigenvalue of a three-by-three finite element problem lies in an interval of width $2^{-20}$. With Julia 1.10, regenerate the proof and compare it with the checked-in file.

```sh
scripts/certify-triangle.sh --matrix 2 2 6 2 0 0.001 2.01 0 0 > Matrix.lean
cmp Tests/Matrix.lean Matrix.lean
```

## What can ShapeAnalysis do?

- **[Bound eigenvalues on polygonal domains](#eigenvalue-bounds-on-polygonal-domains).** Combine certified matrix bounds with a finite element error estimate. For triangles, generate Lean proofs directly from rational vertex coordinates.
- **[Enclose several eigenvalues at once](#what-follows-for-the-laplacian).** Bound the first two Dirichlet eigenvalues of a scalene triangle to within $10^{-9}$ using two polynomial trial functions.
- **[Prove that an eigenvalue is simple](#the-second-eigenvalue-of-a-triangle).** Separate the second Dirichlet eigenvalue from both neighbors on every non-equilateral triangle.
- **[Track changes in the spectrum](docs/affine-variation.md).** Estimate how isolated eigenvalues change when a domain is stretched or sheared.
- **[Optimize a shape](ShapeAnalysis/Optimization/RightMinimum.lean#L83).** Prove existence of a minimizer for the first Dirichlet eigenvalue in a family of right triangles of fixed area.
- **[Recover geometric information](ShapeAnalysis/Applications/Rectangles.lean).** Determine the two side lengths of a rectangle from its area and perimeter, up to exchange.

See the [library map](#library-map) for further applications, including [molecular geometry](docs/water-optimization.md). Examples for the continuous Dirichlet spectrum require the [external SpecGeo sources](docs/integration.md#continuous-spectrum).

## Eigenvalue bounds on polygonal domains

Let $T$ be the interior of the scalene triangle with vertices $(0,0)$, $(2,0)$ and $(0.001,2.01)$. Its squared side lengths are $4$, $4.040101$ and $8.036101$. We seek the Dirichlet eigenvalues in nondecreasing order, counting multiplicities.

```math
-\Delta u=\lambda u\quad\text{in }T,\qquad
u=0\quad\text{on }\partial T,\qquad
u\in H^1_0(T)\setminus\{0\}.
```

<p align="center">
  <img src="docs/figures/scalene-mesh.svg" width="360" alt="Scalene triangle subdivided into 16 triangles. The three numbered interior nodes give the matrix order. The twelve boundary values vanish.">
</p>

Two midpoint refinements give 16 triangles. The three numbered nodes give a basis $\phi_1,\phi_2,\phi_3$ of the continuous piecewise linear space $V_h\subset H^1_0(T)$. For $1\le k\le3$, the [min–max principle](ShapeAnalysis/Spectrum/SpecGeo.lean) gives

```math
\lambda_k(T)=\min_{\substack{S\subset H^1_0(T)\\ \dim S=k}}
\max_{0\ne v\in S}R(v)
\le \min_{\substack{S\subset V_h\\ \dim S=k}}
\max_{0\ne v\in S}R(v)=\mu_k,\quad
R(v)=\frac{\int_T|\nabla v|^2}{\int_T|v|^2}.
```

For the energy projection $P_h$ onto $V_h$, [Liu, *Appl. Math. Comput.* **267** (2015), Thm. 2.1](https://doi.org/10.1016/j.amc.2015.03.048) gives the lower bound.

```math
\begin{gathered}
\|v-P_hv\|_{L^2(T)}\le C_h\|\nabla(v-P_hv)\|_{L^2(T)}
\quad(v\in H^1_0(T))\\{}
\Longrightarrow\quad
\frac{\mu_k}{1+C_h^2\mu_k}\le\lambda_k(T)\le\mu_k
\quad(1\le k\le 3).
\end{gathered}
```

The [Lean theorem](ShapeAnalysis/Numerics/FEM/Projection.lean#L55) takes a verified $C_h$ as input. For computable finite element error estimates on polygons, see [Liu and Oishi, *SIAM J. Numer. Anal.* **51** (2013), Thm. 3.3](https://doi.org/10.1137/120878446).

### A three-node mesh

The nodal values $c\ne0$ solve $Ac=\mu Bc$. In the order shown, the [stiffness and mass matrices](docs/p1.md) are

```math
A=\frac{1}{8080200}
\begin{pmatrix}
16076202&-4038101&-3998000\\{}
-4038101&16076202&-2000\\{}
-3998000&-2000&16076202
\end{pmatrix},\qquad
B=\frac1{96}\begin{pmatrix}6&1&1\\1&6&1\\1&1&6\end{pmatrix}.
```

Here $A_{ij}=\lvert T\rvert^{-1}\int_T\nabla\phi_i\cdot\nabla\phi_j$ and $B_{ij}=\lvert T\rvert^{-1}\int_T\phi_i\phi_j$. The [Lean certificate](Tests/Matrix.lean) uses [Intval2Lean’s inertia theorem](vendor/intval2lean/Intval2Lean/IndexedSpectrum.lean#L106) to enclose the second root of $\det(A-\mu B)=0$.

```math
\frac{40060359}{1048576}\le\mu_2\le\frac{5007545}{131072}.
```

<details>
<summary>Generated Lean theorem, proof term and axiom audit</summary>

The [checker](ShapeAnalysis/Certificates/MatrixBounds.lean) verifies that $B$ is positive definite. For the endpoints $\ell$ and $r$, each of $A-\ell B$ and $rB-A$ has one negative pivot. The zero-based index `i := 1` selects the second eigenvalue.

```lean
theorem checked :
    Indexed.RankedEigenvalue (Quad.realFactor (T.stiffness E))
      (Quad.realFactor (RatTriangle.mass E)) i b :=
  matrixBounds (T.stiffness E) (RatTriangle.mass E) i b D L U
    (fun j k => (entries j k).1) (fun j k => (entries j k).2.1) (by decide +kernel)
    (fun j k => (entries j k).2.2.1) (fun j k => (entries j k).2.2.2)
    (by decide +kernel) (by decide +kernel)
```

**Complete generated `Matrix.lean`**

```lean
import ShapeAnalysis.Certificates.MatrixBounds
import Intval2Lean.Audit

namespace ShapeAnalysis.MatrixCertificate
open Verified Intval2Lean FEM FEM.Lattice
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def T : RatTriangle where
  x := ![2,1/1000,0]
  y := ![0,201/100,0]
  valid := by decide +kernel

def E : Numbering 2 3 := enumerate 2
def b : Box := ⟨40060359/1048576, 5007545/131072⟩
def i : Fin 3 := 1
def D : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,1/6,1/6],![0,1,1/7],![0,0,1]]
  pivot := ![1/16,35/576,5/84]
def L : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,30424344543029/13495449844542,30256148758325/13495449844542],![0,1,738392817293430627823082275/743513574366389798865305077],![0,0,1]]
  pivot := ![-2249241640757/5648469196800,743513574366389798865305077/457371796463129013623193600,296620757415525729263308359079877/3149785141658414142084317489751864115200]
def U : LDL 3 where
  support := ![∅,{0},{0,1}]
  weight := ![![1,3803043109963/1686931483074,3782018636875/1686931483074],![0,1,11537387592460088019683875/11617399067650801761371893],![0,0,1]]
  pivot := ![281155247179/706058649600,-11617399067650801761371893/7146435389441722181222400,27610538610083359383691132229/6151923823177368101993655161231769600]

private theorem entries : ∀ j k,
    T.stiffness E k j = T.stiffness E j k ∧
    RatTriangle.mass E j k = D.entry j k ∧
    T.stiffness E j k - b.lo * RatTriangle.mass E j k = L.entry j k ∧
    b.hi * RatTriangle.mass E j k - T.stiffness E j k = U.entry j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> decide +kernel

theorem checked :
    Indexed.RankedEigenvalue (Quad.realFactor (T.stiffness E))
      (Quad.realFactor (RatTriangle.mass E)) i b :=
  matrixBounds (T.stiffness E) (RatTriangle.mass E) i b D L U
    (fun j k => (entries j k).1) (fun j k => (entries j k).2.1) (by decide +kernel)
    (fun j k => (entries j k).2.2.1) (fun j k => (entries j k).2.2.2)
    (by decide +kernel) (by decide +kernel)

#intval2lean_check checked
end ShapeAnalysis.MatrixCertificate
```

**Proof term and axiom dependencies printed by Lean**

Append the following commands to `Matrix.lean` and run `lake env lean -j1 -DautoImplicit=false Matrix.lean`.

```lean
namespace ShapeAnalysis.MatrixCertificate
open Verified Intval2Lean FEM FEM.Lattice
set_option pp.proofs true in
#print checked
#print axioms checked
end ShapeAnalysis.MatrixCertificate
```

```text
theorem ShapeAnalysis.MatrixCertificate.checked : Indexed.RankedEigenvalue (Quad.realFactor (T.stiffness E))
  (Quad.realFactor (RatTriangle.mass E)) i b :=
matrixBounds (T.stiffness E) (RatTriangle.mass E) i b D L U (fun j k => (entries j k).left)
  (fun j k => (entries j k).right.left) checked._proof_1_1 (fun j k => (entries j k).right.right.left)
  (fun j k => (entries j k).right.right.right) checked._proof_1_2 checked._proof_1_3
'ShapeAnalysis.MatrixCertificate.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean gives the auxiliary proofs generated by `decide +kernel` names such as `checked._proof_1_1`. The [axiom check](vendor/intval2lean/Intval2Lean/Audit.lean) rejects transitive dependencies outside the three listed axioms.

</details>

### What follows for the Laplacian?

For the same triangle, **[Intval2Lean](https://github.com/ryendo/Intval2Lean)** certifies the inertia of [residual matrices](docs/cluster.md#counting-by-inertia) built from two degree-16 polynomials. This gives strict bounds of width below $10^{-9}$ without a mesh error estimate.

```math
\begin{aligned}
12.273945473093 &< \lambda_1(T) < 12.273945474019,\\{}
24.551219568079 &< \lambda_2(T) < 24.551219569004.
\end{aligned}
```

After the [SpecGeo setup](docs/integration.md#continuous-spectrum), regenerate both proofs with

```sh
scripts/certify-triangle.sh --cluster 16 2 2 0 0.001 2.01 0 0 > Sharp.lean
```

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

For the triangle with vertices $(2,0)$, $(1/8,2)$ and $(0,0)$, a degree-eight polynomial gives the strict bounds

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

### Generated theorem for the open triangle

The result uses `Set.Ioo` for an open interval. The first argument `0` to [`T.temple`](ShapeAnalysis/Certificates/Temple.lean) is the number of preceding levels. All data and inequalities are discharged in the generated file.

```lean
theorem checked :
    Triangle.eigenvalue T.frame.triangle 1 ∈
      Set.Ioo ((12126319833307/1000000000000 : ℚ) : ℝ) ((12132399570677/1000000000000 : ℚ) : ℝ) := by
  exact T.temple 0 A 8 q M 0 (T.affineLo 10 t) (12126319833307/1000000000000) (12132399570677/1000000000000)
    (by intro h; omega)
    (T.affine_box 2 10 t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
```

<details>
<summary>Complete generated Temple.lean, including the polynomial and integer moments</summary>

```lean
import ShapeAnalysis.Certificates.Temple
import ShapeAnalysis.Inverse.RatioBoxes
import Intval2Lean.Audit

namespace ShapeAnalysis.TempleCertificate
open FEM FEM.Reference.Poly
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false

def T : RatTriangle where
  x := ![2,1/8,0]
  y := ![0,2,0]
  valid := by decide +kernel

def A : Operator := ⟨1024,-2313,288,-2304⟩
def t : ℚ := 5002440810494413036319/10000000000000000000000

def q : Terms := [
  ⟨0,0,-100000000000000000000000000000000⟩,
  ⟨1,0,-73178073623333525050920955735845⟩,
  ⟨0,1,-73257400127122051163726299117024⟩,
  ⟨2,0,49170830051271265351689748800289⟩,
  ⟨1,1,24740777248071469960014918600001⟩,
  ⟨0,2,49419925202182998624764602020783⟩,
  ⟨3,0,19193717933297204405326676019619⟩,
  ⟨2,1,-16453832027181567007912289175258⟩,
  ⟨1,2,-16495822297831441242842238866031⟩,
  ⟨0,3,19254759745119677873766199578406⟩,
  ⟨4,0,-11749587253019498106276701063401⟩,
  ⟨3,1,7102980046759985885160995294040⟩,
  ⟨2,2,-1614406194329423933328869812713⟩,
  ⟨1,3,7199522501661479895047207863233⟩,
  ⟨0,4,-11855028324076602039177123551911⟩,
  ⟨5,0,1257574523145545435735940931322⟩,
  ⟨4,1,-232694903366945075258719530210⟩,
  ⟨3,2,-1142418926108621962231005969714⟩,
  ⟨2,3,-1114725812767254834025160620097⟩,
  ⟨1,4,-262223165512545962449651964763⟩,
  ⟨0,5,1277695973037110296599648893618⟩]
def M : Moments := ⟨112215879792679819125456520376279011135714213020782912276116848330345294145786289848320,
  1361122659512480552151089610085624060751837698910378197090721837867377550070864622387200,
  16513683969906909099763509069956994379896022804808076893679568630077949256911276335759360⟩

theorem checked :
    Triangle.eigenvalue T.frame.triangle 1 ∈
      Set.Ioo ((12126319833307/1000000000000 : ℚ) : ℝ) ((12132399570677/1000000000000 : ℚ) : ℝ) := by
  exact T.temple 0 A 8 q M 0 (T.affineLo 10 t) (12126319833307/1000000000000) (12132399570677/1000000000000)
    (by intro h; omega)
    (T.affine_box 2 10 t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#intval2lean_check checked

end ShapeAnalysis.TempleCertificate
```

</details>

<details>
<summary>Proof term and axiom dependencies printed by Lean</summary>

Append these commands to `Temple.lean` and run `lake env lean -j1 -DautoImplicit=false Temple.lean`.

```lean
namespace ShapeAnalysis.TempleCertificate
open FEM FEM.Reference.Poly
set_option pp.proofs true in
#print checked
#print axioms checked
end ShapeAnalysis.TempleCertificate
```

```text
theorem ShapeAnalysis.TempleCertificate.checked : T.frame.triangle.eigenvalue 1 ∈
  Set.Ioo ↑(12126319833307 / 1000000000000) ↑(12132399570677 / 1000000000000) :=
RatTriangle.temple T 0 A 8 q M 0 (T.affineLo 10 t) (12126319833307 / 1000000000000) (12132399570677 / 1000000000000)
  (fun h => Decidable.byContradiction fun a => checked._proof_1 h)
  (RatTriangle.affine_box T 2 10 t checked._proof_2 checked._proof_3 checked._proof_4 checked._proof_5).left
  checked._proof_6 checked._proof_7 checked._proof_8 checked._proof_9
'ShapeAnalysis.TempleCertificate.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Further eigenvalue examples

The [certification guide](docs/certification.md) gives the inputs and resource limits. These examples use SpecGeo.

| Method | What it proves |
|---|---|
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

### A reference spectrum

For the [right isosceles triangle of leg length three](docs/sine-spectrum.md), the exact levels are $\lambda_k=N_k\pi^2/9$, where $N_k$ enumerates $m^2+n^2$ for integers $0\lt n\lt m$ with multiplicity. For example, $N_{19}=N_{20}=65$. The table compares two conforming spaces with three degrees of freedom. Each interval in the numerical columns encloses a discrete Ritz value.

| Rank | [Uniform P1, 16 elements](docs/p1.md) | [Quartic space](docs/quartic-fem.md) | Continuous eigenvalue |
|---|---|---|---|
| 1 | $[6.9511309,6.9511310]$ | $[5.8898990,5.8898991]$ | $5\pi^2/9$ |
| 2 | $256/15$ | $40/3$ | $10\pi^2/9$ |
| 3 | $[22.9155357,22.9155358]$ | $[18.1101009,18.1101010]$ | $13\pi^2/9$ |

[Centroid subdivision](docs/centroid-fem.md) gives a one-dimensional Ritz value of 8. [Equilibrated fluxes](docs/refinement.md) supply further bounds on the projection error.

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

See [coverage and remaining problems](docs/status.md), [design notes](docs/design.md) and the generated [API index](docs/api.md).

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
