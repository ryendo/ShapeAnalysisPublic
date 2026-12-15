# Shape optimization of the ten-electron water Hamiltonian

**Status.** Lean gives two-sided energy bounds, eliminates the common scale, bounds the forces at a possible minimizer and excludes a region of short, nearly equal bonds at small angles. The claim that a global minimizer exists and that every such minimizer has angle between 104 and 105 degrees remains open for this Hamiltonian.
The [electronic eigenvalue theorem](../ShapeAnalysis/Schrodinger/WaterEigenvalue.lean)
requires a realization of the form domain and a coercivity estimate.
No rotational constants or fitted potential enter these proofs.

## Objective

In atomic units let $x=(r_1,r_2,\theta)$ give the two OH distances and
the H–O–H angle in degrees. The [nuclei](../ShapeAnalysis/Schrodinger/Water.lean)
have charges $8,1,1$. Both collinear limits are allowed except at a collision.
[The angle at oxygen](../ShapeAnalysis/Schrodinger/NuclearAngle.lean)
is the angle between the two OH displacement vectors.

Let $T(u)$ be half the sum of the ten squared gradient norms integrated
over electronic configuration space. Let $W_x(u)$ contain all 45
electron pairs, all 30 electron–nucleus attractions and all three nuclear
repulsions. The latter enter as a constant because $u$ has unit mass.
The [admissible states](../ShapeAnalysis/Schrodinger/Molecule.lean) are
real and antisymmetric within each of two spin classes of size five.
The slice regularity and integrability requirements are in `Trial`.
Write

$$
V(x)=\inf_u(T(u)+W_x(u)),\qquad E_*=\inf_x V(x).
$$

Identifying this domain with a core of the full physical Hamiltonian
requires a density argument. The distinction also matters for electronic
cusps. The results on the variational problem below use exactly `Trial`.

## Elimination of scale

Order the lengths using [exchange symmetry](../ShapeAnalysis/Schrodinger/WaterSymmetry.lean).
Put $q=(s,1,\theta)$ with $0<s\le1$ and write $rq=(rs,r,\theta)$.
The case $s=1$ is allowed without being imposed. For $c>0$ the normalized
[dilation](../ShapeAnalysis/Schrodinger/Dilation.lean) in 30 dimensions is

$$
u_c(X)=c^{15}u(cX),\qquad
\mathcal E_{q/c}(u_c)=c^2 T(u)+c W_q(u).
$$

In this display $u_c$ denotes the scaled wave function.
The change of variables preserves the spin conditions and all the slice
hypotheses, and its inverse uses $1/c$. Hardy's inequality gives $T(u)>0$.
Consequently [the rescaled energy](../ShapeAnalysis/Schrodinger/WaterScale.lean)
$r^2 V(rq)=\inf_u(T(u)+rW_q(u))$ is concave in $r$.
Minimizing the quadratic in $c$ yields

$$
G_q(u)=\frac{\max(0,-W_q(u))^2}{4T(u)},\qquad
\inf_{r>0} V(rq)=-\sup_u G_q(u),\qquad E_*=-\sup_{q,u}G_q(u).
$$

For $W_q(u)\ge0$ the value zero is approached as $c$ decreases to zero.
The [ray identity](../ShapeAnalysis/Schrodinger/WaterProfile.lean)
and [global identity](../ShapeAnalysis/Schrodinger/WaterOptimization.lean)
do not require an eigenfunction. The same argument gives the quantitative
virial estimate

$$
\left(\sqrt{T(u)}-\sqrt{-E_*}\right)^2
\le \mathcal E_x(u)-E_*.
$$

Thus any joint minimizing sequence has kinetic energy tending to $-E_*$.
An attaining pair satisfies $2T+W=0$.

## Electronic bounds

Let $V_{nn}$ denote the nuclear repulsion. For every allowed geometry the [lower](../ShapeAnalysis/Schrodinger/WaterScreening.lean) and [upper](../ShapeAnalysis/Schrodinger/WaterUpper.lean) estimates give

$$
-\frac{44065}{128}\le V(x)-V_{nn}(x)\le-\frac{341}{16}.
$$

The same endpoints enclose $E_*$. In fact the infimum along **each** ray of fixed angle and length ratio belongs to this interval, since the nuclear cost tends to zero as both lengths tend to infinity. Thus the upper endpoint cannot separate any two angles.

### Electron repulsion

Fix one nuclear center $A$ and write $r_i=|x_i-A|$. With $a=145/16$ and $b=1/8$, put $D(r)=a/(r+b)-1/(4r)$. The [pair estimate](../ShapeAnalysis/Schrodinger/PairScreening.lean) gives, off the collision sets,

$$
\sum_{i<j}\frac1{|x_i-x_j|}\ge
\sum_i D(r_i)-\frac{a^2}{4b}.
$$

Indeed the triangle inequality gives the kernel $1/(r_i+r_j)$. Expand the integral of $(\sum_i e^{-r_i t}-a e^{-bt})^2$ over the positive half-line and remove the diagonal terms $1/(2r_i)$ before dividing by two. The [integral version](../ShapeAnalysis/Schrodinger/PairIntegral.lean) proves that the collision sets have zero volume and identifies each correction term with its integral over one-electron slices.

To bound the remaining one-electron energy, set $F(r)=6+(119/160)/(r+7/40)$. The [weighted flux identity](../ShapeAnalysis/Schrodinger/ScreenedCoulomb.lean) and completion of the radial square use

$$
F^2-2F/r-F'\le 36-20/r+2D(r).
$$

After clearing positive factors the numerator is proportional to $28672r^2-7400r+483$. [Intval2Lean checks the Gram matrix](../ShapeAnalysis/Schrodinger/Quadratic.lean) with diagonal entries $28672,483$ and off-diagonal entry $-3700$. The kinetic energy plus $-10/r+D(r)$ is therefore bounded below by $-18$ times the mass. Average the three center estimates with weights $8/10,1/10,1/10$. The pair repulsion then occurs once, and the total loss is $10\cdot18+a^2/(4b)=44065/128$.

### A compact trial

For a ball of radius $L$ centered at $A$ use the [orbital](../ShapeAnalysis/Schrodinger/CompactOrbital.lean) $v(z)=(L^2-|z-A|^2)_+^2$. Radial polynomial integration gives

$$
\frac{\int |\nabla v|^2}{2\int v^2}=\frac{11}{2L^2},
\qquad
\frac{\int v^2/|z-A|}{\int v^2}=\frac{693}{256L}.
$$

Take $L=1/2$ at oxygen. For $R\ge1$ center nine more balls of radius $R$ at $3Ri\,e_1$ for $1\le i\le9$. In the [alternating product](../ShapeAnalysis/Schrodinger/SeparatedTrial.lean), fixing nine electron positions leaves at most one contributing permutation. Each slice is therefore a multiple of a single orbital. On the support of a nonzero term one electron lies in the oxygen ball and all pair distances are at least $R$.

The oxygen orbital contributes $22-8(693/128)=-341/16$ hartree. Dropping the remaining attractions gives the normalized [trial estimate](../ShapeAnalysis/Schrodinger/WaterUpper.lean)

$$
\mathcal E_x(u_R)\le V_{nn}(x)-\frac{341}{16}+\frac{55}{R^2}+\frac{100}{R}.
$$

The last two terms bound the outer kinetic energy and [all pair interactions](../ShapeAnalysis/Schrodinger/WaterPacking.lean). Letting $R$ tend to infinity proves the upper bound. This trial allows nine electrons to escape, so it leaves the dissociation comparison open.

## An excluded range of angles and lengths

Write $d$ for the H–H distance in bohr. For every shape $x$ and $0<t<1/8$, [Water.hh_competitor](../ShapeAnalysis/Schrodinger/WaterSeparation.lean) produces a shape $z$ with

$$
V(z)\le (1-8t)\left(V(x)+\frac1{d+t}-\frac1d\right).
$$

Move the hydrogen farther from oxygen a distance $t$ along the H–H line away from the other hydrogen. Its distance from oxygen cannot decrease. The change of electronic potential is at most $8tT(u)$ by Hardy's inequality. Dilate the trial with inverse length $1-8t$ and scale the new nuclear configuration accordingly. The [coefficient of the kinetic energy](../ShapeAnalysis/Schrodinger/WaterMove.lean) becomes $(1-8t)^2+8t(1-8t)=1-8t$, so one can take the original infimum.

For a global minimizer, letting $t$ decrease to zero gives $1\le 8(-E_*)d^2$. A finite move gives a quantitative exclusion even without attainment. If $d\le1/50$ then $V(x)\ge50-44065/128$. Taking $t=1/2000$ gives $V(z)+1/30<V(x)$. By the cosine law,

$$
d^2=(r_1-r_2)^2+4r_1r_2\sin^2(\theta\pi/360).
$$

Consequently [Water.small_angle_gap](../ShapeAnalysis/Schrodinger/WaterAngleExclusion.lean) proves $V(x)>E_*+1/30$ whenever both OH lengths are at most $2$, their difference in absolute value is at most $9/1000$, and $\theta\le 1/2$ degree. All three restrictions matter in this corollary. The comparison leaves most of the angular domain undecided.

## Two tests at the angular endpoints

Take $r_2=R$, let $n$ point from O to the second H, and put
$\alpha=\theta\pi/180$. Define two dimensionless quantities

$$
\begin{aligned}
F_x(u)&=-R^2\sum_{i=1}^{10}\int
   u(X)^2\frac{(X_i-Rn)\cdot n}{|X_i-Rn|^3}\,dX-8,\\
P_x&=\frac{R^2(R-r_1\cos\alpha)}{d^3}.
\end{aligned}
$$

Here each integral is taken first in $X_i$, then in the other coordinates.
The subtraction of eight accounts for the O–H repulsion.
For fixed $u$, the [first variation](../ShapeAnalysis/Schrodinger/WaterForce.lean)
of the full energy in $R$ is $(F_x(u)-P_x)/R^2$.
The [moving pole estimate](../ShapeAnalysis/Schrodinger/CoulombForce.lean)
uses Hardy's inequality to control a term of arbitrarily small integral
in a difference quotient. For [continuity of the field](../ShapeAnalysis/Schrodinger/WaterFieldContinuity.lean),
split off a neighborhood of the pole and translate coordinates in that part
only. The local majorant is a multiple of $|z|^{-2}$ on the unit ball in
three dimensions. The remaining part is bounded by the mass density.

The [geometric inequalities](../ShapeAnalysis/Schrodinger/WaterForceAngles.lean)
are strict even at the endpoints.

| Angle in degrees | Choice of second H | Nuclear term |
| --- | --- | --- |
| $\theta\le104$ | $R\ge r_1$ | $P_x>0.31725$ |
| $105\le\theta$ | $R\le r_1$ | $P_x<0.31512$ |

The cosine law gives $2d P_x=R+R(R^2-r_1^2)/d^2$. For the first row
$d^2\le2(1-\cos(104\pi/180))R^2$, and the reverse bound at 105 degrees
holds in the second row. The [cosine bounds](../ShapeAnalysis/Schrodinger/DegreeBounds.lean)
and Intval2Lean rational interval products suffice for these comparisons.

**What a counterexample would require.** Suppose $x$ minimizes $V$
outside the open interval. Exchange the two hydrogen labels if needed.
For every $\delta,\varepsilon>0$,
[Water.forbidden_response](../ShapeAnalysis/Schrodinger/WaterForceOptimization.lean)
gives a trial $u$ and $r$ with $|r-R|<\delta$. At $x_r=(r_1,r,\theta)$,

$$
\mathcal E_{x_r}(u)\le \mathcal E_x(u)<E_*+\varepsilon.
$$

In the first row $F_{x_r}(u)>0.31725$, and in the second
$F_{x_r}(u)<0.31512$. The proof [minimizes](../ShapeAnalysis/Schrodinger/WaterForceLimit.lean)
$\mathcal E_{x_r}(u)+(r-R)^2$ on a small closed interval. An accurate
enough trial puts that minimum in the interior. Its derivative gives
$F_{x_r}(u)=P_{x_r}-2(r-R)r^2$. This argument uses neither an electronic
eigenfunction nor differentiability of $V$. It gives necessary conditions,
and the electronic response in either row is still possible under the
estimates proved here.

### Restrictions from the virial estimate

Write $A=44065/128$ and $N=8/r_1+8/R+1/d$. At every global minimizer the
[radial bound and scaling inequality](../ShapeAnalysis/Schrodinger/WaterForceRegion.lean)
give

$$
|P_x+8|\le8R^2(-E_*),\qquad
aN\le a^2A+(2a-1)E_*\quad(0<a\le1).
$$

Indeed $|F_x(u)+8|\le8R^2 T(u)$, and $T(u)$ tends to $-E_*$ along the
trials above. At the scaled geometry the screened electronic lower bound
gives $aN-a^2 A\le (1-a)T(u)+a\mathcal E_x(u)$. Taking the same limit
proves the second inequality. In particular $N\le44065/256$ at $a=1/2$.
If $\theta\ge90$ degrees, $P_x\ge0$, so $1/R^2\le -E_*$. The choice
$a=4/5$ gives $8/R+3/(4R^2)\le 4A/5$, hence $R>0.068$ bohr.
The same holds after exchange. The predicate
[Water.candidate](../ShapeAnalysis/Schrodinger/WaterForceOptimization.lean)
combines these bounds with $d>1/50$ and eliminates $E_*$ for every
$a\in[1/2,1]$. [A test of the geometric restrictions](../Tests/WaterGeometry.lean)
proves that all triples in $[1,2]^2\times[90,180]$ satisfy this predicate.
Both angular endpoints survive, even when the two OH lengths vary independently.
Their energies still need to be compared or their electronic forces bounded.

## Attainment and angles

To impose $r\le B$, replace the unconstrained choice of inverse radius by

$$
c_B=\max\left(B^{-1},-W_q(u)/(2T(u))\right),\qquad
S_B(q,u)=-c_B^2T(u)-c_B W_q(u).
$$

For a closed set of angles $C$, [Water.reaches_iff](../ShapeAnalysis/Schrodinger/WaterAttainment.lean)
proves that a global minimizer with angle in $C$ exists exactly when
some finite $B>0$ gives the full unrestricted supremum using $S_B$ with
$\theta\in C$. The proof uses [attainment under closed constraints](../ShapeAnalysis/Schrodinger/WaterMinimum.lean)
and a sublevel bound that excludes nuclear collisions.

The theorem `angle_optimization_iff` takes $C$ first to be the whole
angle space, then the closed complement of $(104,105)$. In the latter
case, exclusion means that for every finite cap an unrestricted trial
strictly beats a uniform upper bound on the constrained scores.
The margin can depend on the cap. These two comparisons have yet to be
established for water.

## From a form to a spectral bound

In a Hilbert realization of the completed form let $a$ and $m$ denote the
energy and mass bilinear forms. The embedding must preserve all overlaps
and trial energies, and its image must be dense in the mass unit sphere.

Suppose that $a+s m$ is coercive for some real $s$ at each shape. The [operator pencil](../ShapeAnalysis/Schrodinger/WaterSpectrum.lean) represents $a-\lambda m$ by the Riesz map. Its first real parameter for which zero belongs to the spectrum is $V(x)$. Below that parameter coercivity gives invertibility. At the endpoint, positivity and a bounded inverse would give a strictly better lower bound on every normalized trial, contradicting the definition of $V(x)$.

The electronic bound allows a common shift of $345$. Define $R_x$ by $(a+345m)(R_x u,v)=m(u,v)$ at shape $x$. In a family of such realizations on a common Hilbert space, [Water.spectral_supremum](../ShapeAnalysis/Schrodinger/WaterSpectralOptimization.lean) proves

$$
\sup_x\max\sigma_{\mathbb R}(R_x)=(E_*+345)^{-1}.
$$

The right side belongs to the spectrum at $x$ exactly when $x$ minimizes $V$. The small-angle exclusion bounds every real spectral point in that region strictly below $(E_*+1/30+345)^{-1}$. These assertions do not assume a simple eigenvalue or attainment over shapes. The construction of the Hilbert realization from the physical domain remains open here.

For a unit trial $e$ of energy $\mu$, suppose the residual has dual norm at
most $\eta$ and

$$
a(y,y)-\mu m(y,y)\ge \kappa\lVert y\rVert^2
\quad\text{when }m(e,y)=0,\qquad \kappa>0 .
$$

[Water.Realization.certified_ground](../ShapeAnalysis/Schrodinger/WaterGap.lean)
gives $\mu-\eta^2/\kappa\le V(x)\le\mu$ and a simple weak ground
eigenfunction. The proof makes the shifted form coercive with a rank-one
addition and solves for the eigenfunction using Lax–Milgram.
Intval2Lean checks positive semidefiniteness of an enclosed matrix using
a rational LDL factorization. The estimate connecting that matrix to
every vector in the complement, including all omitted modes, remains
an analytic input.

With a coercive shift by 501 hartree, `spectral_angle` identifies the
optimal geometries with those realizing the largest resolvent eigenvalue
$(E_*+501)^{-1}$ under the stated hypotheses. It requires the rank-one
test only at minimizing geometries.

## Finite exclusion by length intervals

[Water.angle_from_segments](../ShapeAnalysis/Schrodinger/WaterSegments.lean)
uses a trial upper bound $-K$ with $K\ge0$. For each normalized shape
under consideration the two endpoint estimates

$$
r^2(V(rq)+K)>K(b-a)^2/4\qquad(r=a,b)
$$

exclude the entire length interval $[a,b]$. This follows by concavity
and $(r-a)(b-r)\le(b-a)^2/4$. Intval2Lean checks the two endpoint
cell calculations. Completing this route requires a competitive trial
upper bound, continuum lower bounds, a cover of the competing angles
and length ratios, and a comparison beyond the cap.

## From a residual to a signed force

Fix a shape $x$, a threshold $b$ and a sign $\sigma\in\{-1,1\}$.
The predicate `ForceSide` asks for $\varepsilon,\gamma>0$ such that
$\sigma(F_{x_r}(u)-b)\ge\gamma$ for all $r$ close enough to $R$ and all
trials with $\mathcal E_x(u)<V(x)+\varepsilon$. A global minimizer
would then satisfy $\sigma(P_x-b)>0$.

Suppose the electronic forms at nearby geometries share the same trial
embedding, and $8T(u)\le K\|u\|^2$ in form coordinates. The
[finite displacement estimate](../ShapeAnalysis/Schrodinger/WaterForceForms.lean)
extends to the entire form domain by density. Polarization and the
derivative at each fixed trial yield the [comparison](../ShapeAnalysis/Schrodinger/WaterForceComparison.lean)

$$
|F_{x_r}(u)+8-t^2(F_{x_r}(v)+8)|
\le r^2 K\|u-tv\|\|u+tv\|.
$$

Take a unit reference trial $v$ with energy $\mu$, residual bound $\eta$
and complement bound $\kappa$ as above. Set $t=m(v,u)$ and $y=u-tv$.
Choose $g<\sigma(F_x(v)-b)$, $L>R^2K\|v\|$ and $M>R^2K+|8+b|$.
For $p\ge0$ and $\gamma>0$ the
[interval certificate](../ShapeAnalysis/Schrodinger/WaterForceCertificate.lean)
tests

$$
\begin{pmatrix}g-\gamma&-(L+p\eta)\\
-(L+p\eta)&p\kappa-M-\gamma\end{pmatrix}\succeq0.
$$

Evaluating on $(|t|,\|y\|)$ gives
$\sigma(F_{x_r}(u)-b)+p(\mathcal E_x(u)-\mu)\ge\gamma$
for all nearby $r$. Thus the margin $\gamma/2$ works in `ForceSide`
with $\varepsilon=\gamma/(2(p+1))$.

**Numerical scope.** [One rational LDL check](../ShapeAnalysis/Schrodinger/WaterForceBudget.lean)
uses $g=10^{-4}$, $L=320$, $M=42$, $\kappa=10^{-3}$, $\eta=10^{-11}$,
$\gamma=1/50000$ and $p=4\cdot10^{12}$. These are sufficient tolerances.
The check proves the matrix inequality. No ten-electron residual,
complement bound or reference field satisfying the tolerances has been
certified here.

### Remaining inputs for the spectral conclusion

The [conditional spectral theorem](../ShapeAnalysis/Schrodinger/WaterForceSpectrum.lean)
uses a reference shape $c$ with both OH lengths at most two bohr.
It requires a common Hilbert realization with a coercive shift and
$K=8$. The following tests are restricted to $V(x)\le V(c)$.

* For $R\ge r_1$ and $R>2$, `TailTest` requires `ForceSide` with
  $(b,\sigma)=(P_x,1)$. A minimum under any larger cap would violate this
  sign by the one-sided version of the penalized minimization. This
  traps the capped minima and proves global attainment.
* Within the cap, only candidates passing the geometric tests above
  need electronic estimates. In the two rows of the table the test uses
  $(b,\sigma)=(0.31725,-1)$ and $(0.31512,1)$ respectively. Each requires
  a trial of form norm below ten with the stated residual and complement
  estimates and $\sigma(F_x(v)-b)>10^{-4}$.
* Inside the desired angular interval the theorem uses a positive
  complement bound to obtain a ground eigenfunction.

These premises remain open for water. Under them the supremum
$(E_*+345)^{-1}$ is attained by a resolvent eigenvalue. Every shape
whose real spectrum contains it minimizes the energy and has angle
strictly between 104 and 105 degrees.
