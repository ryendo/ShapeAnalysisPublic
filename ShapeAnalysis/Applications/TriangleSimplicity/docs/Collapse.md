# Thin triangles by comparison with a fixed strip

[`simple_thin`](../TriangleSimplicity/Thin.lean) proves second-level simplicity on every normalized triangle of height $0\lt y\le0.0262$. All estimates in this part, including the finite certificates, have Lean proofs. In physical units [`thin_margin`](../TriangleSimplicity/Thin.lean) gives
```math
\lambda_3-\lambda_2\ \ge\ \frac{0.8}{(2y)^{4/3}}.
```

[The extension to larger heights](Bands.md) gives half this margin through $y=0.3247$.

## A test in the original coordinates

Write $a,b,c$ for the lengths of the sides opposite vertices $1,0,2$ respectively. For any nondegenerate triangle, [`simple_of_base`](../TriangleSimplicity/Thin.lean) proves simplicity from the single condition
```math
4b^2c^2-(b^2+c^2-a^2)^2 \le 4\,(0.3247)^2 c^4.
```
The left side is Heron's expression for sixteen times the squared area. Thus the test compares the altitude to side $c$ with $0.3247c$. The polynomial itself is symmetric in the three lengths. Changing the base to a longest side can only increase the right side. The proof in Lean uses these algebraic identities and [invariance under reindexing and scaling](../TriangleSimplicity/Geometry.lean). The base need not be a longest side, and the foot of the altitude may lie beyond an endpoint. The [audit](../Tests/Audit.lean) includes a triangle with apex $(1.2,0.025)$ and unit base, as well as a test at the exact height cutoff.

## Scaling

For a unit-base triangle with apex $(x,y)$, change coordinates from $(X_0,Y_0)$ to $(X,Y)=(2X_0-1,2Y_0)$. Write

```math
s=2x-1,\qquad t=2y,\qquad d=t^{2/3},\qquad
\xi=(X-s)/d,\qquad z=\max\{-\xi/(1+s),\xi/(1-s)\}.
```

The doubled triangle has height function $h=t(1-dz)$ on $dz\lt1$. For $0\lt y\le0.0262$ we have $0\lt d\le0.1401$. The quantity to compare is $d^2(\lambda_k/4-\pi^2/t^2)$. For a function $U$ on the doubled triangle set

```math
M=\int U^2,\qquad Q=d^2\left(\int|\nabla U|^2-\frac{\pi^2}{t^2}M\right).
```

If $U(X,Y)=u((X+1)/2,Y/2)$ then $M=4\thinspace\mathrm{mass}(u)$ and $Q=4\thinspace\mathrm{shiftedForm}(y,u)$.

## Lower bound

The [proof of the third-level estimate](../TriangleSimplicity/Band.lean) uses the [common potential bound](Bands.md) on the interval starting at zero. The following alternative with a fixed linear potential explains the comparison used in the original strip proof. Its separate certificate is included in the full library and is unnecessary for the main theorem.

Start with a smooth function $u$ compactly supported in the open unit-base triangle. The zero extension is smooth. Write
```math
w(\xi,v)=u(x+d\xi/2,yv),\qquad
f(\xi)=\sqrt{2}\int_0^1w(\xi,v)\sin(\pi v)\,dv.
```
By [the geometry of the slices](../TriangleSimplicity/Slices.lean), $w$ vanishes outside $0\lt v\lt1-dz$. The mode is fixed throughout. [Differentiation under the integral](../TriangleSimplicity/FixedMode.lean) gives $f'$ by projecting $w_\xi$. Both functions are continuous and compactly supported. For fixed $\xi$ write $N=\int_0^1 w^2\thinspace dv$, $D=\int_0^1 |w_v|^2\thinspace dv$ and $K=\int_0^1 |w_\xi|^2\thinspace dv$. Then $f^2\le N$ and $|f'|^2\le K$.

The [interval proof](../TriangleSimplicity/IntervalGap.lean) starts by completing a square with $k\cot(k(v-a+\varepsilon))$ for $k=\pi/(b-a+2\varepsilon)$ on $[a,b]$. Letting $\varepsilon$ decrease to zero gives the sharp Dirichlet inequality without singular endpoint evaluations. Use it twice.

1. On $[0,1-dz]$ for $dz\lt1$, the shifted potential satisfies
   $$\frac{\pi^2}{d}\big((1-dz)^{-2}-1\big)\ge2\pi^2 z.$$
   Hence $(D-\pi^2 N)/d\ge 2\pi^2 z f^2$. On empty fibres $w$ vanishes throughout $[0,1]$.
2. On $[0,1]$, subtract $w(\xi,1/2)\sin(\pi v)$ from $w$. This preserves $D-\pi^2 N$ by integration by parts. The difference vanishes at the midpoint, so its energy is at least $4\pi^2$ times its squared norm. That squared norm is at least $N-f^2$ by orthogonal projection. Thus $D-\pi^2 N\ge 3\pi^2(N-f^2)$.

[`Fibre.local_form`](../TriangleSimplicity/Fibre.lean) combines the estimates with weights $0.898$ and $0.102$ to get
```math
K+\frac{D-\pi^2N}{d}-21.3N\ \ge\ |f'|^2+(17.7z-21.3)f^2.
```
[Fubini and the change of variables](../TriangleSimplicity/Flatten.lean) identify the integral on the left with $(Q-21.3M)/(dt)$. [`Barrier.two_zeros`](../TriangleSimplicity/Model.lean) makes the right integral nonnegative under two homogeneous linear conditions $f(c_1)=f(c_2)=0$.

[`smooth_lower`](../TriangleSimplicity/SmoothLower.lean) passes this inequality to the actual third level. Let $N_0$ be the closure in the Dirichlet graph norm of the constrained smooth tests. The quotient by $N_0$ contains a dense image of dimension at most two because smooth tests are dense and two evaluations suffice on them. This image is closed, hence the quotient has dimension at most two. The form inequality persists on $N_0$ by continuity, and every three-dimensional trial space meets $N_0$ nontrivially. This avoids any pointwise evaluation on general Sobolev functions. Consequently
```math
d^2\left(\frac{\lambda_3}4-\frac{\pi^2}{t^2}\right)\ge21.3.
```

### Checking coercivity

The [certificate](../TriangleSimplicity/BarrierData.lean) covers the shape parameter in 22 subintervals. It uses 3,919 quadratic Bernstein pieces in $\xi$ with coordinates and coefficients scaled by $10^8$. On each piece the checked inequality is

```math
F'+F^2\le17.7z-21.3.
```

[The pointwise proof](../TriangleSimplicity/Riccati.lean) bounds the square using convexity in the Bernstein weights. Completing the square gives
$|f'|^2+(17.7z-21.3)f^2\ge(Ff^2)'$ almost everywhere. The boundary values telescope along each chain. The two jumps cost zero at $c_1,c_2$, the initial value is zero, and the final value is nonnegative. The exterior potential is nonnegative on both tails. [The integral proof](../TriangleSimplicity/Barrier.lean) and the whole-line conclusion require no Airy root counts.

## Upper bound

On either wing put $\ell=1+s$ on the left and $\ell=1-s$ on the right. Use $v=z/2$ and set

```math
U(X,Y)=d^{-1/2}p(v)\phi_{h(X)}(Y)\quad(0\le v\le1)
```

with zero extension elsewhere. Each $p(v)=(10000-2802v)g(v)$ has degree at most 11. The two wings agree at $v=0$, vanish at $v=1$ and remain in $dz\le0.2802$. For fixed parameters the pieces have bounded derivatives, agree across the interfaces and have zero boundary trace. The smooth approximation below constructs the $H^1_0$ lift. If its mass vanishes, continuity forces the left polynomial to vanish throughout $(0,1)$, which suffices for [the rank proof](../TriangleSimplicity/Rank.lean).

Since $\langle\phi_h,\partial_X\phi_h\rangle=0$ and $\Vert\partial_X\phi_h\Vert^2=((3+4\pi^2)/12)(h'/h)^2$, the shifted potential is

```math
V(d,\ell,z)=
\frac{\pi^2z(2-dz)+\frac{3+4\pi^2}{12}(d/\ell)^2}{(1-dz)^2}.
```

The contribution of one wing to $Q-21.1 M$ equals

```math
2\int_0^1\left(\frac{|p'|^2}{4\ell}+\ell(V(d,\ell,2v)-21.1)p^2\right)dv.
```

For this normalization the factor in `TrialInput` is $1/2$. Lean chooses a common multiple of these functions which simplifies the change of variables. In physical coordinates put
```math
X_0=x\pm d\ell v,\qquad Y_0=yw,\qquad H(v)=1-2dv,\qquad W(v,w)=p(v)\sqrt{2/H(v)}\sin(\pi w/H(v)).
```
Then $0\lt v\lt1$ and $0\lt w\lt H(v)$, and the Jacobian is $d\ell y$. [The moving-sine calculation](../TriangleSimplicity/Dilation.lean) proves the horizontal and transverse derivative formulas, including
```math
\int_0^H |W_v|^2\,dw=|p'|^2+\frac{3+4\pi^2}{12}\left(\frac{pH'}H\right)^2,\qquad
\int_0^H |W_w|^2\,dw=\pi^2(p/H)^2.
```
[`Ritz.wave_energy`](../TriangleSimplicity/WaveEnergy.lean) integrates the shifted density on the scaled wing. In the unit-base problem each wing contributes $d\ell y\int W^2$ to mass and
```math
\frac{y}{d\ell}\int |W_v|^2+\frac{d\ell}{y}\int |W_w|^2
```
to energy. [`Ritz.physical`](../TriangleSimplicity/WaveForms.lean) verifies the resulting normalization factor $dy$ for the Ritz form. [`Ritz.trial_input`](../TriangleSimplicity/WaveForms.lean) also recovers the rank condition by strict positivity of the left mass if the left polynomial is nonzero anywhere inside. [`Gluing.lift`](../TriangleSimplicity/Lift.lean) constructs that physical trial map and proves both unshifted identifications.

[The potential bound](../TriangleSimplicity/Potential.lean) increases $d$ to $0.1401$ and $\pi^2$ to $9.87$. The factor multiplying $g$ cancels the squared denominator. [The exact integrals](../TriangleSimplicity/Moments.lean) use the common denominator $5354228880$ for monomials through degree 22. Clearing $1-s^2\gt0$ gives a cubic matrix polynomial. [The pencil proof](../TriangleSimplicity/Ritz.lean) checks its four Bernstein matrices on each of seven parameter intervals. This proves the estimate simultaneously for every linear combination of the two trials. Applying this to the lifted functions gives a second shifted level at most $21.1$, leaving a margin of $0.2$.

### Smooth approximation across the seam

In the following construction $v$ denotes the vertical coordinate divided by $y$, and $t$ denotes a horizontal parameter on a wing. Let $L=(x-X_0)/(d(1+s))$ and $R=(X_0-x)/(d(1-s))$. At most one of these is positive. Let $\rho$ be the smooth ramp of [ShapeAnalysis](../../../Analysis/Ramp.lean) at rate $N=n+101$. It vanishes for $Nt\le1$, equals $t$ for $Nt\ge2$ and differs from $t_+$ by at most $2/N$. Its derivative is bounded uniformly in $N$.

Write $P,Q$ for the two polynomial profiles of a fixed linear combination. They satisfy $P(0)=Q(0)$ and $P(1)=Q(1)=0$. The [smooth test sequence](../TriangleSimplicity/Seam.lean) uses
```math
\begin{aligned}
c(t)&=\rho(t)-\rho(t-1),&
A&=P(c(L))+Q(c(R))-P(0),\\{}
H_0&=1-2d(\rho(L)+\rho(R)),&
B&=\rho(v),\\{}
S&=B+\rho(H_0-v),&
H_*&=S+\rho(1/2-S).
\end{aligned}
```
The test is $\sqrt{2/H_{\ast}}\thinspace A\sin(\pi B/H_{\ast})$. The denominator stays regular since $H_{\ast}\ge0.4$. At the seam both ramped horizontal variables are zero on a neighbourhood. The approximants therefore agree smoothly there.

[The support proof](../TriangleSimplicity/Support.lean) shows that a nonzero value requires $L,R\lt1.1$, hence $H_0\ge0.68$. It also requires $Nv\ge1$ and $N(H_0-v)\ge1$. Indeed if the top ramp vanishes there, then $v\ge0.6$ and $B=H_{\ast}=v$, so the sine vanishes. The two weak inequalities persist on the support. Each true sloping height exceeds $v$ on that closed band because $4d\lt1$. This places the entire support inside the open triangle.

[Uniform derivative bounds](../TriangleSimplicity/Approx.lean) and [convergence of both graph components](../TriangleSimplicity/Realize.lean) give an element of the Dirichlet space. At a fixed point the approximants eventually agree on a neighbourhood with a single smooth function, and that neighbourhood may shrink with $n$. On each open wing [the function is the prescribed wave](../TriangleSimplicity/Agreement.lean). It vanishes past $t=1$. [The change of variables](../TriangleSimplicity/Change.lean) splits the integral at the apex abscissa, discards null endpoints, and identifies both squared gradient components. Finally [`Gluing.lift`](../TriangleSimplicity/Lift.lean) applies the construction to the two coordinate vectors and checks the identities on every real linear combination.
