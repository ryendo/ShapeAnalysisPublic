# Certifying a triangle

The scripts take coordinates in order $x_0,y_0,x_1,y_1,x_2,y_2$. Integers, fractions and fixed-point decimals represent exact rationals. Either orientation is valid. The rank starts at one and includes multiplicity.

Run `lake build` once with the pinned Lean toolchain. Julia 1.10 needs no additional packages. Standard output contains Lean source only after the checker succeeds. Redirect to a new path, since a shell truncates an existing output file before launching a command.

## Matrix bounds with the default build

```sh
scripts/certify-triangle.sh --matrix 2 2 6 2 0 0.001 2.01 0 0 > Matrix.lean
```

The first three arguments after `--matrix` are the mesh depth, one-based rank and digits of absolute precision. Lean constructs the [rational matrices](../ShapeAnalysis/Numerics/FEM/Rational.lean) and checks the mass factorization and two shifted factorizations. The [result](../Tests/Matrix.lean) encloses the selected root of the generalized matrix eigenvalue problem.

All commands below require the [optional SpecGeo build](integration.md#continuous-spectrum).

## Direct polynomial bounds

```sh
scripts/certify-triangle.sh --temple 8 1 2 0 0.125 2 0 0 > Temple.lean
scripts/certify-triangle.sh --ratios 16 2 0 0 2.01 0 0 > Ratios.lean
```

The first argument after either flag is the polynomial degree, from 3 through 16. With `--temple` the next argument is the one-based rank. The [degree 8 proof](../Tests/Temple.lean) gives $12.126319833307\lt\lambda_1\lt12.132399570677$ on a scalene triangle. The [degree 16 proof](../Tests/Ratios.lean) encloses the first three continuous levels and both spectral ratios on a different triangle. The degree controls the trial space. The resulting interval width depends on the trial and spectral gaps.

The generator uses the last vertex as the image of the reference right angle. If neighboring bounds overlap, try a different vertex order. A nonpositive lower bound or a shift outside the required interval can also prevent certification. The [proof guide](temple.md) explains the sign tests, the search and the verified noise bound.

For multiple uses in a single Lean project, append an optional name after the six coordinates, for example `CaseA`. This places declarations under `ShapeAnalysis.TempleCertificate.CaseA` or `ShapeAnalysis.RatioCertificate.CaseA`. Use distinct names when importing multiple proofs of the same kind.

## Simultaneous enclosures

```sh
scripts/certify-triangle.sh --cluster --radius 0.001 12 3 2 0 0.7 1.875 0 0 > Cluster.lean
```

After the optional positive radius, specify the polynomial degree $d$ from 4 through 16, the number $n$ of leading levels from 2 through 6 and the six vertex coordinates. The dimension $(d-1)(d-2)/2$ must be at least $n$. An optional final name extends the namespace `ShapeAnalysis.ClusterCertificate`.

The [cluster method](cluster.md) verifies a lower comparison at rank $n+1$ and two residual inertia counts for each requested rank. At isolated levels it can also certify projection errors. For $n\ge3$ it checks both spectral ratios and the distance bound against the right isosceles reference. The flag `--radius` additionally transfers the eigenvalue bounds to real triangles in the labelled vertex neighborhood. The generator emits a positive gap theorem wherever the transferred intervals are disjoint. Omitting the flag retains the center certificates.

If the exterior bound is too low, try another vertex ordering. Increasing the degree may help if the trial space gives large residuals. Small degrees and well-separated exterior bounds are useful starting points. Large degrees and long clusters can require substantial checking time and memory.

## Shape derivatives

Use `--derivatives` followed by a degree from 4 through 17 and the six vertex coordinates. The checker needs three isolated levels, a lower bound at rank four and verified projection errors. It combines the [gradient moments and error bounds](affine-variation.md) with interval arithmetic for the determinant of the logarithmic ratio map. An interval containing zero leaves invertibility undecided. See the [generator](../scripts/derivatives.jl) for the optional name and the tests for further conclusions.

## Finite elements and geometric comparison

```sh
scripts/certify-triangle.sh 2 2 6 0 0 3/2 0 0.25 2 > Triangle.lean
lake env lean -DautoImplicit=false Triangle.lean
```

The first three arguments select mesh depth, rank and digits of absolute precision for the discrete interval. The [generated example](../Tests/Generated.lean) covers the triangle with vertices $(0,0),(3/2,0),(1/4,2)$. The theorem `ritz` gives the discrete eigenvalue and the original projection estimate. The theorem `rate` uses the full mesh to bound the projection error. The theorem `checked` takes the best certified endpoints from the following comparisons.

| Method | Lower bound | Upper bound |
|---|---|---|
| P1 with a sweep | Corrected lower Ritz endpoint using the data and sweep constants | Upper Ritz endpoint |
| P1 on a full grid | $l/(1+lA_T/4^d)$ for lower Ritz endpoint $l$ | Upper Ritz endpoint |
| Affine comparison | Reference level divided by the upper squared stretch | Reference level divided by the lower squared stretch |
| Strip | $\pi^2/h^2$ for the shortest altitude $h$ | None |

The computed discrete rank-two interval is $[26913463/524288,53826927/1048576]$. Its width is below $10^{-6}$. For the continuous eigenvalue, outward rounding of the final theorem gives $[11.5090,51.3334]$. More digits in the discrete solve cannot remove the discretization error.

The local P1 matrices are rebuilt in Lean. Julia searches for two rational shifts and supplies exact triangular factors of the shifted matrices. [LDL](../ShapeAnalysis/Certificates/LDL.lean) verifies each entry of $W^\mathsf{T}\operatorname{diag}(p)W$, proves that the unit triangular $W$ is invertible and counts the negative pivots. The search skips zero leading pivots. The abstract checker permits zero diagonal values. The [continuum comparison](../ShapeAnalysis/Certificates/TriangleP1.lean) uses the same physical vertices.

Depth 2 has 16 elements and three interior degrees of freedom. This is the end-to-end regression size. The generator accepts depths 2 through 4. The larger proofs can exhaust memory or time, and the search uses dense exact arithmetic. Use `scripts/check-generators.sh --full` to reproduce the regression tests. The generators include transitive axiom checks for their main conclusions.

## Choosing a depth before assembly

```sh
scripts/certify-triangle.sh --accuracy 2 6 0 0 3/2 0 0.25 2 > Accuracy.lean
```

The first two arguments after the flag give the one-based rank $k$ and the number of digits $s$ in the absolute tolerance $10^{-s}$. The [search](../scripts/accuracy.jl) starts at depth two and uses the [mesh estimates](p1-convergence.md#quantitative-error-bounds) together with affine bounds for levels $1,3,k$. It checks that the mesh contains rank $k$ and that both error estimates meet the requested tolerance. Lean verifies the chosen depth independently.

For the [example](../Tests/Accuracy.lean), depth 20 suffices. The theorem `eigenvalue_error` bounds $\mu_{20,2}-\lambda_2$ between zero and $10^{-6}$. The theorem `ratios_error` bounds the maximum absolute error in the two ratios by $10^{-6}$ on the same mesh. In Lean, `p1Ratios 18` refers to depth $18+2$. The [inverse API](../ShapeAnalysis/Inverse/P1Accuracy.lean) uses this offset because the first three discrete levels exist from depth two onwards.

The bounds can be conservative. This grid has more than 500 billion interior nodes. The command proves an approximation guarantee for the exact Ritz values without computing them. A numerical enclosure of the continuous level would also require a certified discrete solve and allowance for its error.

## Direct comparison at any rank

```sh
scripts/certify-triangle.sh --affine 7 2 0 0.125 2 0 0 > Affine.lean
```

Here the first argument after the flag is the rank. The last vertex corresponds to the right angle of the reference triangle. A nearly orthogonal pair of edges of comparable length gives a tighter enclosure. The [example](../Tests/Affine.lean) gives $60.2662\leq\lambda_7\leq68.2893$ after outward rounding.

Write $G$ for the two-by-two Gram matrix of the edges from the last vertex, $\tau=\operatorname{tr}G$ and $t\geq0$ for a rational satisfying

```math
(G_{11}-G_{22})^2+4G_{12}^2\leq t^2,\qquad t<\tau.
```

The [proof](../ShapeAnalysis/Certificates/AffineTriangle.lean) checks the affine map and bounds the squared stretching factors by $(\tau\pm t)/18$. If $N$ is the entry at rank $k$ in the ordered list of $m^2+n^2$ for $0\lt n\lt m$, the resulting bounds are

```math
\frac{2 N\pi^2}{\tau+t}\leq\lambda_k\leq\frac{2 N\pi^2}{\tau-t}.
```

Lean checks both adjacent lattice counts and uses proved decimal bounds on $\pi$. The input rank is independent of any FEM dimension. Very high ranks can still exceed the kernel evaluation budget.
