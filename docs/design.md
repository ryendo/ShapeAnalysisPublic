# Design and scope

## Common data

A shape family consists of a type $X$, an admissible set $S$ and a specified equivalence relation $R$. An objective or an observation is a function on the chosen representation. Working on $S$ allows constraints and estimates to refer to parameters before quotienting. A fundamental region requires a coverage proof, and two boundary points may still represent the same shape.

For [triangles](../ShapeAnalysis/Geometry/Triangle.lean), $X$ consists of three affinely independent planar points. The open domain is the interior of their convex hull. Area is its Lebesgue measure. Congruence uses an affine isometry of the open regions and includes reflections and vertex permutations. Dividing by the square root of area gives a unit-area representative. The spectral API also provides a representative with first eigenvalue one.

### Optimization

[MinimizesUpTo](../ShapeAnalysis/Optimization/Problem.lean) requires $a\in S$, global minimality of $J(a)$ on $S$ and

$$
x\in S\quad\Longrightarrow\quad
(J(x)=J(a)\ \Longleftrightarrow\ x\sim_R a).
$$

For existence alone use $\exists a\in S,\ \mathrm{IsMinOn}(J,S,a)$. Several inequivalent minimizers require a description of the whole minimizing set. A quantitative stability result must specify the deficit, the distance to that set, the exponent and the dependence of its constants.

[Radial minimization](../ShapeAnalysis/Optimization/Radial.lean) treats a star-convex parameter cell about $a$. A positive directional derivative $DJ(x)[x-a]$ at every other point gives strict minimality by a mean value argument on the radial segment.

### Inverse problems

[Invariance](../ShapeAnalysis/Geometry/Symmetry.lean) means that equivalent shapes have the same observations. [Identification](../ShapeAnalysis/Inverse/Identification.lean) is the converse. `ClassifiesOn` combines both implications. Constructing a reconstruction map, characterizing feasible data and bounding the effect of noise are separate questions.

The observation vector $(\lambda_1,\lambda_2,\lambda_3)$ contains scale information lost in $(\lambda_2/\lambda_1,\lambda_3/\lambda_1)$. [The ratio reduction](../ShapeAnalysis/Inverse/Inverse.lean) retains all multiplicities. Eigenfunction observations also need a sign convention or an invariant of the eigenspace.

On a convex chart, [inverse_bound](../ShapeAnalysis/Inverse/Stability.lean) uses a fixed bounded linear map $B$ with $\lVert B DF(x)-I\rVert\le q<1$ uniformly. The mean value inequality gives

$$
(1-q)\lVert y-x\rVert\le\lVert B\rVert\,\lVert F(y)-F(x)\rVert.
$$

This works even with more observations than parameters. Pointwise nonsingularity alone would leave global injectivity unresolved. If symmetries duplicate a parameter, establish a representative convention separately.

## Global certificates

The [cover lemmas](../ShapeAnalysis/Certificates/Cover.lean) allow overlapping cells and arbitrary index sets. This combines finite partitions, analytic treatment of degeneracy and local uniqueness proofs.

- For optimization, prove $J(a)\le U$. On each $S\cap C_i$ prove either a uniform lower bound strictly above $U$ or a direct strict comparison for every point inequivalent to $a$. Use the second argument wherever equality can occur.
- For identification, check all ordered pairs $C_i\times C_j$, including the diagonal. A real statistic of the same observation can vary with the pair. Strictly separated closed intervals suffice. Touching endpoints, overlapping cells and single-cell comparisons require refinement, another statistic or a direct local proof.
- Record the passage from a calculation at one parameter to a bound valid on its whole cell. The pointwise and uniform quantifiers matter at every interface.

## Dependencies

`import ShapeAnalysis` exposes the mathlib-only modules listed in the [root file](../ShapeAnalysis.lean). The [default build](integration.md) checks `ShapeAnalysisCore`. The extended build checks `ShapeAnalysisAll`. Moving a file into a subject directory leaves the declaration namespace stable.

| Layer | Mathematical contract |
|---|---|
| Geometry and analysis | Affine changes of variables, test functions and extension to the zero-trace graph |
| Spectrum and variation | Variational levels, spectral gaps and derivatives of forms on a common reference space |
| Optimization and inverse | Admissibility, equivalence, equality, identification and quantitative estimates |
| Numerics and certificates | Exact Gram identities, matrix inertia, projection estimates and global covers |
| Applications | [Worked examples](../ShapeAnalysis/Applications/README.md) |

See the worked proofs for [centroid elements](centroid-fem.md), [quartic functions](quartic-fem.md), [midpoint refinement](refinement.md), [rational P1 matrices](p1.md) and [exact spectral counting](sine-spectrum.md).

## Research directions

The [coverage report](status.md) distinguishes checked theorems, required inputs and open problems for each topic.

The variation API proves [affine first derivatives](affine-variation.md) and [second derivatives and ordered splitting](second-variation.md). For inverse affine motion the library constructs a differentiable branch at a simple level. At a multiple level the min–max proof uses the entire eigenspace. Extending the second-order estimates to general nonlinear domain deformations and recovering arbitrary triangles from three eigenvalues remain open.
