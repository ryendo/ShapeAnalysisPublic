# Simplicity of the second Dirichlet eigenvalue

Let $T$ be a nondegenerate Euclidean triangle. We impose zero Dirichlet data on the boundary of its open interior and count the eigenvalues with multiplicity. If $T$ is not equilateral, then

```math
\lambda_1(T)<\lambda_2(T)<\lambda_3(T)\,.
```

The [main theorem](TriangleSimplicity/Theorem.lean) also states directly that the second real weak eigenspace has dimension one. [The counting argument](TriangleSimplicity/Spectrum.lean) identifies its dimension with the jump of the spectral counting function. The [audit](Tests/Audit.lean) checks this statement on the interior of the convex hull of three Euclidean vertices.

## Quantitative separation

[Normalize](TriangleSimplicity/Geometry.lean) a longest side to the segment $[0,1]$ on the horizontal axis. The remaining vertex $(x,y)$ satisfies $x\ge 1/2$, $y\gt0$ and $Z=x^2+y^2\le 1$. The theorem `normalized_gap` gives a single estimate away from the equilateral point.

```math
0<\frac14-\frac{y^2}3
\le (2y)^{4/3}\bigl(\lambda_3(T)-\lambda_2(T)\bigr)\,.
```

The [first gap](docs/First.md) holds on every triangle. For the second gap, three estimates cover the normalized family.

| Region | Proof of separation |
|---|---|
| $0\lt y\le 0.3247$ | [A transverse lower estimate](docs/Bands.md) and two trial functions give $(2y)^{4/3}(\lambda_3-\lambda_2)\ge 0.4$. The [thin limit](docs/Collapse.md) admits a stronger estimate. |
| $y\gt0.3247$ and $Z\le 1.5x+0.1$ | [Five exact matrix tests](docs/Moments.md) give $y^2\lambda_2\le\tau-1/20$ and $y^2\lambda_3\ge\tau$ with $\tau=75.75+80(Z-1.5x)$. |
| $y\gt0.3247$ and $Z\gt1.5x+0.1$ | [The double eigenvalue of the equilateral triangle](docs/EquilateralSpectrum.md) splits under the deformation. The [gap estimate](docs/Equilateral.md) uses [exact integrals](docs/EquilateralIntegrals.md) of the reference modes. |

The [pentagon argument](TriangleSimplicity/MomentCertified.lean) uses one trial plane and one pair of linear constraints at all five vertices. Affine dependence of the two quadratic form inequalities extends their signs to the entire pentagon. The [height estimate](docs/Moments.md#one-height-bound) combines these bounds.

## Verification

The Lean modules and audit come from [triangle-dirichlet-simplicity at eb15c55](https://github.com/ryendo/triangle-dirichlet-simplicity/tree/eb15c55ada0f6dcb0466f948b45824b54cb14da0). This application imports the surrounding ShapeAnalysis library directly. Use its [optional SpecGeo setup](../../../docs/integration.md#continuous-spectrum) first. Run these commands **from the repository root**.

```sh
lake build TriangleSimplicity.Theorem
scripts/check-simplicity.sh
```

The first command builds the proof of the main theorem. The script also builds the additional mesh examples, checks the printed types and axiom dependencies against [the reference output](evidence/Audit.txt) and runs the rejection tests. To inspect just the main results, use the following Lean file.

```lean
import TriangleSimplicity.Theorem

#check TriangleSimplicity.normalized_gap
#check TriangleSimplicity.middle_bounds
#check TriangleSimplicity.strict_gaps
#check TriangleSimplicity.second_dirichlet_eigenvalue_is_simple
#print axioms TriangleSimplicity.main
```

To reproduce the integer data with Python's standard library, run

```sh
cd ShapeAnalysis/Applications/TriangleSimplicity
python3 -B scripts/moments.py | diff -u evidence/Moments.txt -
python3 -B scripts/moment_factors.py --check
python3 -B scripts/barriers.py | cmp - TriangleSimplicity/BarrierData.lean
```

The [integer checks](TriangleSimplicity/MomentCheck.lean) are part of the Lean proof. Python is only needed to regenerate the data.
