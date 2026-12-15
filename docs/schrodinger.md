# Coulomb systems and effective models

The proofs use atomic units. Import `ShapeAnalysisCore` and open
`ShapeAnalysis.Schrodinger`, or import individual modules from the
[source directory](../ShapeAnalysis/Schrodinger).

## Hydrogen and the molecular ion

For every positive charge $Z$, [ground_eigenpair](../ShapeAnalysis/Schrodinger/Cartesian.lean)
proves that $u(x)=e^{-Z|x|}$ satisfies the three-dimensional Coulomb equation
almost everywhere and attains the Rayleigh minimum $-Z^2/2$.
The Laplacian is a sum of second derivatives on Cartesian lines.
[Admissible](../ShapeAnalysis/Schrodinger/Hydrogen.lean) requires finite integrals,
positive mass and [radial flux conditions](../ShapeAnalysis/Schrodinger/Coulomb.lean)
at the nucleus. Competitors can depend on direction.
Changing the exponent to $b>0$ raises the quotient by exactly $(b-Z)^2/2$.
Identification with a self-adjoint realization on its full Sobolev domain
remains open in this library.

[Prolate.binding](../ShapeAnalysis/Schrodinger/Binding.lean) proves that the
axisymmetric prolate variational energy of the hydrogen molecular ion has
a global minimizing separation. Every minimizer satisfies

$$
0.89 < R < 11,\qquad -723/1000 \le E(R) \le -189/326 < -1/2.
$$

Here $R$ is in bohr and $E$ includes nuclear repulsion. In coordinates
$x=\xi-1$ and $y=\eta$, the [electronic domain](../ShapeAnalysis/Schrodinger/Prolate.lean)
uses the entire half-strip. With the integrals $K,A,M$ defined there,
$R^2E(R)$ is the infimum of $(2K-4RA)/M+R$. It is concave in $R$.
The upper bound evaluates [a single exponential](../ShapeAnalysis/Schrodinger/Slater.lean)
at $R=2$. Two integrated flux identities give a lower envelope over all
admissible states. [Two rational LDL checks](../ShapeAnalysis/Schrodinger/BindingBound.lean)
in Intval2Lean certify its uniform lower bound.
The proof does not establish equivalence to the full Cartesian molecular
Hamiltonian, attainment of the electronic infimum, or uniqueness of $R$.

## Water

[The molecular energy](../ShapeAnalysis/Schrodinger/Molecule.lean) includes every
electron pair, every nucleus pair and all electron–nucleus attractions.
The real trial space imposes exchange antisymmetry within each spin class.
The [water system](../ShapeAnalysis/Schrodinger/Water.lean) has charges 8, 1, 1
and ten electrons in two groups of five. Coordinates are two labeled OH lengths
in bohr and the HOH angle in degrees. Both collinear limits are included when
the nuclei are distinct.

[An alternating bump function](../ShapeAnalysis/Schrodinger/Antisymmetric.lean)
gives a [normalized trial state](../ShapeAnalysis/Schrodinger/Trial.lean).
The slice conditions in `Trial` apply at every center and are independent of
nuclear positions. The Coulomb lower bound and this construction give a finite
infimum $V$ at every allowed geometry. This does not assert an electronic
eigenfunction at the infimum.

[Hardy's inequality](../ShapeAnalysis/Schrodinger/Hardy.lean) controls the change
in attraction under a [nuclear displacement](../ShapeAnalysis/Schrodinger/Displacement.lean).
Write $W=V-V_{nn}+1000$, where $V_{nn}$ is nuclear repulsion.
If $d$ is the sum of the nuclear displacements weighted by charge, then

$$
W(x)/(1+16d) \le W(y) \le (1+16d) W(x).
$$

This estimate survives the infimum without a gap hypothesis.
[Water.continuous and Water.bounded_minimum](../ShapeAnalysis/Schrodinger/WaterMinimum.lean)
prove continuity and attainment for every common upper bound $B>0$ on the
two OH lengths. A sublevel bound on nuclear repulsion excludes collisions.
To remove $B$, `minimum_of_confinement` needs a bounded sublevel at the energy
of one allowed geometry.

[Orthogonal changes of electronic coordinates](../ShapeAnalysis/Schrodinger/Orthogonal.lean)
preserve the common trial domain. A reflection interchanges the directions
of the OH bonds. [Water.exchange_value](../ShapeAnalysis/Schrodinger/WaterSymmetry.lean)
then gives equal energies after exchanging the two lengths.
For a search ball centered at equal lengths, the exterior energy comparison
can be restricted to the half where the first length is no larger than the
second. Uniqueness in the labeled chart would imply equal lengths at the
minimum. A pair of distinct minimizing geometries interchanged by reflection
is still possible under the symmetry result alone.

[The water angle calculations](water-angle.md) include a spectroscopic
reconstruction near 104.48 degrees and an independent study of three
quadratic fits to electronic energies.

### The open angle problem

[Water shape optimization](water-optimization.md) eliminates one length
variable exactly, characterizes attainment and angle exclusion, and
relates the variational infimum to a resolvent eigenvalue under explicit
form estimates. The electronic part $V-V_{nn}$ lies between $-44065/128$ and $-341/16$ hartree.
[An explicit nuclear variation](../ShapeAnalysis/Schrodinger/WaterAngleExclusion.lean) excludes H–H distances at most $1/50$ bohr with a uniform energy margin. This gives an angular exclusion for short, nearly equal bonds.

[Water.certify_cells](../ShapeAnalysis/Schrodinger/Cells.lean) is conditional.
The conclusions are a unique global geometry in these coordinates, an
angle in $[104,105]$ degrees and coordinate errors at most $\varepsilon/m$.
A proof needs all of the following inputs.

1. A ball in the physical chart centered at angle 104.5 degrees, a derivative
   of the true variational energy there, and a force residual at most $\varepsilon$.
2. A uniform lower Hessian bound $m>0$ on the ball with $\varepsilon/m\le 1/2$.
   [Curvature](../ShapeAnalysis/Schrodinger/Equilibrium.lean) checks an interval
   LDL certificate for the Hessian minus $mI$ and requires a proof of enclosure.
3. A trial upper bound at the center, electronic lower bounds at the cell
   samples, and a geometric cover of the remaining bounded region.
   Intval2Lean checks interval subtraction, multiplication and the strict
   exclusion margin. The [test fixtures](../Tests/Schrodinger.lean) exercise
   this arithmetic only.
4. An energy comparison beyond the length cap, including dissociation.

[Water.angle_from_cover](../ShapeAnalysis/Schrodinger/Cells.lean) isolates the
weaker question of the angle. It uses the last two types of input with
the cover restricted to ordered lengths and angles outside the desired
interval. These hypotheses imply global attainment and put every minimizing
angle in the interval, without a force estimate or a uniqueness assumption.

Neither route has the electronic and dissociation bounds for water yet.
No measured bond angle serves as an electronic estimate.

## Indexed levels, crossings and phases

- [Splitting.enclose](../ShapeAnalysis/Schrodinger/Ranked.lean) transfers
  an Intval2Lean ranked finite pencil interval $[a,b]$ at index $i$ to
  $[l,b]$ for variational level $i+1$. The omitted modes must satisfy a lower
  bound $d>l$ and a coupling estimate with $\eta^2\le(a-l)(d-l)$.
  Identifying this level as an isolated eigenvalue requires spectral information.
- [Crossing.detect](../ShapeAnalysis/Schrodinger/Crossing.lean) uses a real
  symmetric two-state operator with traceless coefficients $f$ represented
  as one complex number. If $f$ is continuous on the unit disk and
  $|f(z)-z|<1$ on the boundary, there is an interior degeneracy.
  A periodic nonzero upper eigenvector would contradict the sign change
  along the loop. [Blocks.crossing](../ShapeAnalysis/Schrodinger/Reduction.lean)
  identifies the full shifted kernel with a real plane given a complementary
  inverse, a traceless reduction and the stated boundary error bound.
  No specific molecular reduction is supplied.
- [CurieWeiss.finite_error](../ShapeAnalysis/Schrodinger/Thermodynamic.lean)
  bounds the pressure error by $\delta_n+\log(n+1)/n$ when the perturbation
  of the Boltzmann exponent per spin is uniformly at most $\delta_n$.
  At unit coupling and zero field, the limiting pressure with $\log 2$
  subtracted is zero for $0\le\beta\le1$ and positive for $\beta>1$.
  It is [nonanalytic at 1](../ShapeAnalysis/Schrodinger/Phase.lean).
  The proof includes the finite spin sum and its limit. This is an independent
  mean-field model. A derivation from electronic structure remains open.

## Reproduction

Use the [pinned sources](integration.md) and run

```sh
lake exe cache get
lake build
lake env lean -j1 -DautoImplicit=false Tests/Schrodinger.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v ShapeAnalysis.Schrodinger
python3 scripts/generate-api.py --check
```

The [axiom audit](../Tests/Schrodinger.lean) accepts only `propext`,
`Classical.choice` and `Quot.sound` for its named declarations.
The module replay uses the imported dependencies.
