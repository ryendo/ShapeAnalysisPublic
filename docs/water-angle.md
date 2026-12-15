# The H–O–H angle of isolated water

The equilibrium angle reconstructed from corrected rotational constants is
about $104.48^\circ$. The Lean theorem determines the unique geometry of a
three-mass rotor for the stated decimal inputs and principal-axis assignment. A separate calculation
uses electronic energies alone. Its two basis sets give different answers.
Proving a bound for the [ten-electron variational infimum](schrodinger.md#the-open-angle-problem)
still requires electronic error estimates and a comparison at large distances.

[Water.bondAngle](../ShapeAnalysis/Schrodinger/NuclearAngle.lean) measures
the Euclidean angle at oxygen in degrees. For every physical geometry,
including unequal bond lengths, `bondAngle_eq` proves that this is the
third coordinate of the nuclear configuration.

## Reconstruction from rotational constants

Use the first isotopologue in [J. Chem. Phys. 122,
214305 (2005), Table V](https://doi.org/10.1063/1.1924506).
The centrifugal-distortion-corrected constants in MHz and empirical
vibration-rotation corrections give

$$
A=835783.3-14960=820823.3,\qquad B=435044.5-(-2248)=437292.5.
$$

The masses in atomic mass units are $m=1.00782503223$ for
[hydrogen-1](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ele=H)
and $M=15.99491461957$ for
[oxygen-16](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ele=O).

Water is an asymmetric top. Take the $b$ axis parallel to the angular
bisector, as shown in [the principal-axis diagram, Fig. 2](https://www.jstage.jst.go.jp/article/jvsj2/60/7/60_17-RV-004/_pdf/-char/ja#page=3).
The assignment of the two constants to the axes matters.
[The inertia calculation](../ShapeAnalysis/Schrodinger/WaterInertia.lean)
starts with two arbitrary positive OH lengths $r_1,r_2$. Let
$\phi=\theta/2$. The centered product of inertia in the plane is

$$
\frac{m(M+m)}{M+2m}(r_1+r_2)(r_1-r_2)\sin\phi\cos\phi.
$$

It vanishes in principal axes. Neither trigonometric factor can vanish
because both diagonal moments are strictly positive. Thus $r_1=r_2$.
Place O at the origin and the two H atoms at $(\pm x,z)$, where
$x=r\sin(\theta/2)$ and $z=r\cos(\theta/2)$. The center of mass has
height $s=2mz/(M+2m)$. The two principal moments are

$$
I_a=Ms^2+2m(z-s)^2,\qquad I_b=2mx^2.
$$

For lengths in angstroms the equations are $AI_a=BI_b=505379$.
The common factor cancels from the angle. Eliminating $r$ gives

$$
\cos\theta=\frac{B(M+2m)-AM}{B(M+2m)+AM}.
$$

[The inversion](../ShapeAnalysis/Schrodinger/Spectroscopy.lean) proves
both directions, including existence of a positive radius. On the physical
angle interval the solution is unique. Rational bounds on $\pi$ and a
sine remainder after reducing the angle prove

$$
104.4828^\circ < \theta < 104.4829^\circ.
$$

The theorem `water_geometry` also gives
$0.95776 < r < 0.95777$ in angstroms. Uniqueness is in internal coordinates.
The widths describe arithmetic with the displayed inputs. Experimental
uncertainties and the accuracy of the vibration-rotation model are separate.
Table VI gives $104.483^\circ$ for this procedure. Omitting the vibrational
corrections puts the inversion strictly between 105 and 106 degrees.

As a sensitivity test, `interval_angle` uses Intval2Lean on the independent
intervals $817000\le A\le825000$, $435000\le B\le440000$,
$1.0078\le m\le1.0079$ and $15.9949\le M\le15.9950$. The conclusion
is $104^\circ<\theta<105^\circ$ throughout this box. These are chosen
test ranges, with no assigned confidence level.

## Electronic calculation

The input to each [quadratic model](../ShapeAnalysis/Schrodinger/WaterFit.lean)
is a grid and ten total energies including nuclear repulsion. Each value
is rounded to the nearest picohartree. The two lengths and the angle are
$r+a(x+z)$, $r+a(x-z)$ and $t+by$. Here $x,y,z$ are dimensionless grid
coordinates. Exchanging H atoms reverses $z$. Centered differences at the
four axis neighbors in $(x,y)$ determine the linear and pure quadratic
terms. The four corners give the mixed derivative. The energy at
$(0,0,1)$ determines the coefficient of $z^2$.

The calculations used all ten electrons in a nonrelativistic restricted
Hartree–Fock calculation followed by CCSD(T), with no frozen orbitals.
The initial search began at 1.00 Å and 110 degrees. The smaller basis
uses cc-pCVTZ on O and cc-pVTZ on H. For the larger basis the script adds
the diffuse shells from aug-cc-pVTZ to the oxygen basis and uses
aug-cc-pVTZ on H. The augmented search started at 0.958 Å and 104 degrees
by rounding the first search result. The fine grid is centered at the
rounded prediction of the augmented grid. No rotational constants enter.

| [Energy inputs](../ShapeAnalysis/Schrodinger/WaterData.lean) | Orbitals | Steps in Å and degrees | Angle of the quadratic minimum in degrees |
|---|---:|---|---|
| `plain` | 71 | 0.0003 and 0.06 | $(103.6839,103.6840)$ |
| `augmented` | 105 | 0.001 and 0.25 | $(104.2886,104.2887)$ |
| `refined` | 105 | 0.0004 and 0.08 | $(104.2891,104.2892)$ |

For $Q=e+Ax^2+By^2+Cxy+Dx+Ey+Fz^2$, put $d=4AB-C^2$.
Positive $A,d,F$ give a unique minimum at $(X,Y,0)$, where
$Y=(CD-2AE)/d$. Completing the square gives

$$
Q(x,y,z)-Q(X,Y,0)\ \ge\ \frac{d}{4Ab^2}\big((t+by)-(t+bY)\big)^2.
$$

The theorem `refined_bond` gives existence on the full physical chart
and the angle bound at every minimizer of the refined quadratic model.
The two bond lengths agree there. For the coarser augmented grid,
[the perturbation theorem](../ShapeAnalysis/Schrodinger/WaterSensitivity.lean)
allows an independent change of at most $0.1$ microhartree to each of
the ten energies. Intval2Lean then places the new minimizing angle in
$(104.16,104.48)$ degrees. This is a sensitivity test of a fit.

### What remains for the electronic infimum

Both augmented fits have angular cost at least 24 microhartree per squared
degree. The `refined_sublevel` theorem places every configuration within
1.5 microhartree of the refined quadratic minimum strictly between 104 and
105 degrees. To apply `Stencil.transfer` to the actual energy $V$, one
sufficient set of estimates is the following. Choose an allowed reference
geometry $c$ and a physical region $U$ with bounded lengths. With $Q$
in picohartree and $V$ in hartree, prove

$$
Q(w)-\min Q\le 10^{12}(V(w)-V(c))+1500000\quad(w\in U),
\qquad
V(w)>V(c)\quad(w\notin U).
$$

The second inequality ranges over allowed configurations and includes
dissociation. These estimates remain unproved. Floating-point CCSD(T)
values give no certified lower bounds on $V$. The angular shift between
bases is much larger than the shift on refining the grid.

## Reproduction

Run the Lean proof and axiom checks from the repository root.

```sh
lake build
lake env lean -j1 -DautoImplicit=false Tests/Schrodinger.lean
```

For an optional independent recomputation, the original environment used
Python 3.14, PySCF 2.15.1, NumPy 2.5.5 and SciPy 1.18.1. Supply a fresh
path for each output. The script prints the Lean inputs and the minimizer
computed with rational arithmetic. The optional exact comparison can
detect last-digit differences across floating-point implementations.

```sh
python3 scripts/water-fit.py plain --output plain.jsonl
python3 scripts/water-fit.py augmented --output augmented.jsonl
python3 scripts/water-fit.py refined --output refined.jsonl
python3 scripts/water-fit.py refined --input refined.jsonl --check
```
