# Applications

The [mathematical guide](../../docs/semantics.md) links the six main applications to their definitions.

The [triangle simplicity proof](TriangleSimplicity) establishes strict gaps on either side of the second Dirichlet eigenvalue for every non-equilateral triangle. It uses the extended build.

Run `lake build` from the repository root for [rectangles](Rectangles.lean). The square minimizes perimeter at unit area. Area and perimeter determine the side lengths up to exchange.

The following examples use the [continuous spectrum build](../../docs/integration.md#continuous-spectrum).

| Example | Result | Further reading |
|---|---|---|
| [Asymmetric pentagon](Pentagon.lean) | A three-node Ritz bound and two strict Dirichlet enclosures | [Projection](../../docs/polygon.md) and [flux counts](../../docs/enclosures.md) |
| [Scalene triangle](ScaleneTriangle.lean) | Projection error and strict bounds on the first two Dirichlet eigenvalues | [Mesh and Lean proofs](../../docs/scalene.md) |
| [Right triangles](RightTriangles) | Existence of a minimizer at fixed area and spectral intervals under independent changes of leg length | [Existence proof](../../docs/right-minimum.md) and [spectral comparison](../../docs/sine-spectrum.md) |
| [Reference triangle](ReferenceTriangle) | Full spectrum with multiplicities, conforming trial spaces and Ritz bounds | [Linear elements](../../docs/p1.md) and [quartic elements](../../docs/quartic-fem.md) |

For a finite matrix calculation with the default build, see [the three-node example](../../Tests/Matrix.lean).
