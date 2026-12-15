# Building and checking the library

## Default build

The [semantic guide](semantics.md) pairs the main definitions and hypotheses with their mathematical meanings.

The [toolchain](../lean-toolchain) selects Lean 4.33.1. The [manifest](../lake-manifest.json) pins [mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies. The [Intval2Lean sources](../vendor/intval2lean) are included at [revision f3d7869](https://github.com/ryendo/Intval2Lean/tree/f3d7869405bdeffb3d810074660c54d6d193f26f).

```sh
lake exe cache get
lake build
lake env bash scripts/check-adapters.sh
```

Use `import ShapeAnalysis` for the [basic definitions](../ShapeAnalysis.lean) or `import ShapeAnalysisCore` for [all default modules](../ShapeAnalysisCore.lean). These include the finite matrix checker, geometric estimates, optimization, and molecular examples. [The CI script](../scripts/ci.sh) also checks the bundled hashes, the README examples and the [API index](api.md). Regenerate the index with `python3 scripts/generate-api.py` after moving or renaming declarations.

With Julia 1.10 on the path, `scripts/check-generators.sh` regenerates the [triangle](../Tests/Matrix.lean) and [pentagon](../ShapeAnalysis/Applications/Pentagon/Matrix.lean) matrix certificates, compares them byte for byte and tests rejection of corrupted factorizations.

## Continuous spectrum

[SpecGeo](../SpectralGeometry.lean) and [its four source modules](../SpecGeo) are part of this repository. The [variational theory](../SpecGeo/Variational.lean) and [Sobolev spaces](../SpecGeo/Forms.lean) use mathlib. The [translation estimate](../SpecGeo/Translation.lean) gives the [Dirichlet Poincaré inequality and compact embedding](../SpecGeo/Dirichlet.lean). The build needs only the pinned Lake dependencies and works from a fresh clone.

```sh
lake exe cache get
lake build ShapeAnalysisAll TriangleSimplicity.Theorem
lake env lean -j1 -DautoImplicit=false Tests/Semantics.lean
lake env lean -j1 -DautoImplicit=false Tests/Variation.lean
lake env lean -j1 -DautoImplicit=false Tests/Scalene.lean
lake env lean -j1 -DautoImplicit=false Tests/Temple.lean
```

Run `scripts/ci.sh --full` for the extended library and all top-level Lean tests. With Julia 1.10, `scripts/check-generators.sh --full` also regenerates the numerical data and checks rejection of corrupted certificates. The checked-in proofs build without Julia. Use `import ShapeAnalysisAll` for the [extended library](../ShapeAnalysisAll.lean).

[The axiom audit](../vendor/intval2lean/Intval2Lean/Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound` in the transitive dependencies of the named targets. Inspect theorem hypotheses separately.

The [triangle simplicity application](../ShapeAnalysis/Applications/TriangleSimplicity) has a separate Lake target. Run `scripts/check-simplicity.sh` to build it and compare its audit with the reference output.

## Indexing and comparison

[SpecGeo](../ShapeAnalysis/Spectrum/SpecGeo.lean) defines `level` for the canonical Sobolev realization with a proof that the index is valid. `level_spec` identifies the optional spectral value with `some` of this real number. Problems with domain-dependent index validity need a proof or an optional value.

[Intval2Lean](../ShapeAnalysis/Certificates/Intval2Lean.lean) supplies a symmetric pencil with positive definite mass. `RankedEigenvalue` includes sorted roots counted with multiplicity and membership of the selected root in a closed interval. Matrix index $i:\mathrm{Fin}\thinspace n$ corresponds to the positive Dirichlet rank $k=i+1$. Julia input uses [one-based indexing](https://github.com/ryendo/Intval2Lean/blob/f3d7869405bdeffb3d810074660c54d6d193f26f/docs/operations.md#numbered-eigenvalues). Removing a nullspace or counting a Neumann zero mode requires its own correspondence.

For each $x\in S$, let $t\in[\ell,u]$ be the selected Ritz value and $Q_x$ the continuous Rayleigh quotient. [dirichlet_enclosure](../ShapeAnalysis/Certificates/Dirichlet.lean) takes nondecreasing $L,U$ on the interval and two comparisons.

| Bound | Quantifiers |
|---|---|
| Lower | For every admissible $k$-dimensional space $V$, some nonzero $w\in V$ satisfies $L(t)\le Q_x(w)$. |
| Upper | For some admissible $k$-dimensional space $V$, every nonzero $w\in V$ satisfies $Q_x(w)\le U(t)$. |

The conclusion is $L(\ell)\le\lambda_k^D(\Omega(x))\le U(u)$ for every $x\in S$. `EnclosesOn` also holds vacuously on empty cells. Existence needs a separate witness.

## Conforming approximation

[Conforming](../ShapeAnalysis/Numerics/FEM/Ritz.lean) requires an embedding $V:\mathbb R^n\to H^1_0(\Omega)$ satisfying $\lVert\nabla Vz\rVert_2^2=z^TAz$ and $\lVert Vz\rVert_2^2=z^TBz$ for every vector. [Projection](../ShapeAnalysis/Numerics/FEM/Projection.lean) constructs the Ritz projection. A bound $\lVert w\rVert_2\le C\lVert\nabla w\rVert_2$ for every energy-orthogonal residual is `V.ErrorBound C`.

Suppose $\ell\ge0$ and the negative indices of $A-\ell B$ and $uB-A$ are at most $k-1$ and $n-k$, respectively. [Inertia](../ShapeAnalysis/Certificates/Inertia.lean) counts strictly negative directions, permitting zero pivots at eigenvalue endpoints. A $k$-dimensional nonnegative space for $uB-A$ maps into the continuous space. In any continuous $k$-dimensional subspace, some nonzero vector has projected coefficients $z$ with $z^T(A-\ell B)z\ge0$, even if $z=0$. Thus

```math
\frac{\ell}{1+C^2\ell}\le\lambda_k(\Omega)\le u.
```

[Tests/Adapters.lean](../Tests/Adapters.lean) checks both the discrete and the corrected continuous intervals. `V.upper` needs only the upper count. For an external mesh one must verify geometry, boundary elimination, entry enclosures and conformity, together with any error due to approximating the domain. See [P1 assembly](p1.md) and [flux certificates](refinement.md).

## Eigenfunction and shape derivative errors

[groundState_error](../ShapeAnalysis/Spectrum/Gap.lean) assumes $\lVert x\rVert_2=1$, $l\le\lambda_1$ and $\lVert\nabla x\rVert_2^2\le U\lt g\le\lambda_2$. With $r=(U-l)/(g-l)$ there exists a normalized ground state $u$ oriented so that $\langle u,x\rangle\ge0$, with

```math
\lVert u-x\rVert_2^2\le2r,\qquad
\lVert\nabla(u-x)\rVert_2^2\le U-l+2Ur.
```

[First variation](../ShapeAnalysis/Variation/Eigenbranch.lean) differentiates energy and mass forms on a fixed space in operator norm. A continuous eigenvector branch normalized at the base point and the left and right eigenvalue identities give $\mu'=A'(u,u)-\mu M'(u,u)$. For the ground state, [derivative_error](../ShapeAnalysis/Variation/Variation.lean) bounds the deviation from $A'(x,x)-lM'(x,x)$ by

```math
2\lVert A'-lM'\rVert\sqrt{1+U}\sqrt{E}
 +(U-l)\lVert M'\rVert(1+U),
\qquad E=U-l+2(1+U)r.
```

The abstract formula above assumes continuity. For $\Omega_t=(I+tA)^{-1}\Omega$, [the affine results](second-variation.md) prove the needed regularity. Import `ShapeAnalysis.Variation.Simple` for the second derivative and its centered error bound, and `ShapeAnalysis.Variation.Splitting` for both one-sided derivatives at any multiplicity. The [worked proofs](../Tests/Variation.lean) include a double level with unequal slopes and a certified second derivative on the pentagon.

## Transfer to a parameter cell

[Pullback](../ShapeAnalysis/Analysis/Pullback.lean) extends changes of variables on tests to the zero-trace graph. [Comparison](../ShapeAnalysis/Spectrum/Comparison.lean) gives $\lambda_k(D)\le a^2\lambda_k(\Omega)$ when an invertible affine map $e$ satisfies $e^{-1}(\Omega)\subset D$ and $\lVert De\rVert\le a$.

Given $\ell\le\lambda_k(T)\le u$, uniform bounds $\lVert De\rVert\le a$, $a\gt0$ and $\lVert D(e^{-1})\rVert\le b$ yield $\ell/a^2\le\lambda_k(eT)\le b^2u$ by [affine_enclosure_on](../ShapeAnalysis/Spectrum/Triangles.lean). The [cover lemmas](../ShapeAnalysis/Certificates/Cover.lean) use these cell estimates. [normalizeFirst](../ShapeAnalysis/Inverse/Inverse.lean) rescales $T$ by $\sqrt{\lambda_1(T)}$.

Record the domain, boundary condition, normalization, rank, mesh, interval inputs, comparison theorem, dependency versions and final declaration with each computational certificate. The [exact spectrum](sine-spectrum.md) provides an independent comparison for the reference triangle.
