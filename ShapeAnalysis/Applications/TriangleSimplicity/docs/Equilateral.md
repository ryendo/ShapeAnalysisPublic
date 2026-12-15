# A finite perturbation estimate near the equilateral triangle

[`Doublet.Frame.simple`](../TriangleSimplicity/Doublet.lean) proves both gaps from a reference form decomposition. The argument works directly with the perturbed energy. There are no small denominators from subtracting almost equal eigenvalues. [`Equi.frame`](../TriangleSimplicity/Frame.lean) constructs this decomposition from [two proved integral identities](EquilateralIntegrals.md) on a single fixed triangle. [`Equi.simple_near`](../TriangleSimplicity/EquiGap.lean) concludes simplicity throughout the sector without any certificate hypotheses.

## The normalized metric

Let $E$ have vertices $(0,0),(1,0),(1/2,h)$, where $h=\sqrt3/2$. Write $u=x-1/2$ for the horizontal displacement of the physical apex and set

```math
S=\begin{pmatrix}1&u/h\\0&y/h\end{pmatrix},\qquad
D=y^2+u^2+h^2,\qquad m=\frac{D}{2y^2}.
```

The [mass isometry](../TriangleSimplicity/Transplant.lean) $v\mapsto (\det S)^{-1/2}v\circ S^{-1}$ preserves mass. On the reference triangle the gradient metric is

```math
S^{-1}S^{-T}
=m\left(I+\eta C\right),\quad
C=\begin{pmatrix}a&b\\b&-a\end{pmatrix},\quad
\eta(a,b)=\frac{1}{D}\left(y^2+u^2-h^2,-2hu\right),\qquad a^2+b^2=1.
```

Take $\eta$ to be the length of the displayed vector. In the normalized chart $y/x\ge1.478$ implies $y\le0.867$ and $1/2\le x\le0.57$ by the disk condition. On this range
```math
D-1.754y=(1+1.478^2)x^2-(1+1.754\cdot1.478)x+1+(y-1.478x)(y+1.478x-1.754).
```
The quadratic in $x$ is convex and negative at both endpoints. The last product is nonpositive. Thus $D\le1.754y$, giving $0\lt\eta\le0.158$ from $\eta^2=1-3y^2/D^2$ away from the equilateral point. This is [`geometry`](../TriangleSimplicity/Short.lean).

Let $A$ denote the reference energy and $B$ its analogue with $C$ inserted between the gradients. Since $C^2=I$, Cauchy–Schwarz gives $|B(v)|\le A(v)$. This single bound is enough to control all the mixed terms.

## Computing the doublet

In reference coordinates $(X,Y)$ put $z=2\pi X/3$ and $r=2\pi Y/(3\sqrt3)$. Use the three real functions

```math
g=2\cos(3z)\sin(3r)-\sin(6r), \qquad
f_1+i f_2=e^{4iz}\sin(6r)+e^{-5iz}\sin(3r)-e^{iz}\sin(9r).
```

They vanish on the three edges. On $X=Y/\sqrt3$ the exponential terms cancel in pairs. On $X=1-Y/\sqrt3$ the three horizontal frequencies of the doublet are congruent modulo 3, so the same cancellation holds with a common phase. Differentiation gives levels $16\pi^2/3$ and $L=112\pi^2/9$.

Here are details for reproducing the integrals. Set $X=p+q/2$, $Y=hq$ on $0\lt p\lt1-q$, $0\lt q\lt1$. Write $c=2\pi i/3$ and $J(n)=\int_0^1 e^{cnt}\thinspace dt$. For $k\ne0$ the area average of $e^{c(kX+lY/\sqrt3)}$ is

```math
\frac{2}{ck}\big(e^{ck}J((l-k)/2)-J((l+k)/2)\big).
```

For $k=0$ use $2\int_0^1(1-q)e^{clq/2}\thinspace dq$. [The exact calculation](../scripts/equilateral.py) gives the diagonal mass matrix $\operatorname{diag}(3/2,3/4,3/4)$ in area averages. After normalizing the doublet, its restriction of $B$ is

```math
\frac{6561}{400}
\begin{pmatrix}
a+\sqrt3 b& b-\sqrt3 a\\{}
b-\sqrt3 a&-a-\sqrt3 b
\end{pmatrix}.
```

[The Lean proof](EquilateralIntegrals.md) verifies these doublet integrals exactly. The [symbolic output](../evidence/Equilateral.txt) is an external check. [`Doublet.matrix`](../TriangleSimplicity/Short.lean) verifies the characteristic polynomial of this matrix for all real directions. Choose orthonormal eigenvectors $e_-,e_+$ for the eigenvalues $\mp K$, with $K=6561/200$.

The [equilateral spectrum proof](EquilateralSpectrum.md) gives the reference modes and the sharper bound $A(w)\ge(64\pi^2/3)\Vert w\Vert_2^2$ on their orthogonal complement. Its $F_{11}$ and $F_{21}$ are respectively $-g$ and $-(f_1+i f_2)$, so the change of signs leaves the displayed quadratic forms unchanged.

## The verified estimate

In the upper estimate use $v=b e_-$ and let $w$ be a multiple of the ground state. In the lower estimate take $v=b e_+$ and let $w$ belong to the complement. Write $R=A(w)$ and take $P=B$ for the upper estimate and $P=-B$ for the lower estimate. In both cases $P(v)=-Kb^2$ and $A(tv+w)=t^2Lb^2+R$. By the quadratic identity for the physical gradient energy, [`Frame.interpolate`](../TriangleSimplicity/Doublet.lean) gives
```math
\left|(t^2-t)(-Kb^2)+tP(v+w)+(1-t)P(w)\right|\le t^2Lb^2+R.
```
Combine the upper inequality at a positive $t$ with the lower one at a negative $t$, choosing the coefficients to cancel $P(w)$. For example, at $t=1/10,-14/85$ the multipliers are $4.4,3.4$ respectively. The bound $L\le123$ yields the following estimates in Lean.

| Subspace | Positive $t$ | Negative $t$ | Upper bound for $P(v+w)$ |
| --- | --- | --- | --- |
| Ground state | $1/10$ | $-14/85$ | $-17b^2+7.8R$ |
| Complement | $3/10$ | $-8/15$ | $15b^2+2.68R$ |
| Either | $1/10$ | $-1/10$ | $-20b^2+10R$ |

For $0\lt\eta\le0.158$ we have $53(1+7.8\eta)\le L-17\eta$ and $210(1-2.68\eta)\ge L-15\eta$. The first two rows and min-max give
```math
\lambda_2\le m(L-17\eta),\qquad \lambda_3\ge m(L-15\eta).
```
Thus [`Frame.wide_gap`](../TriangleSimplicity/Doublet.lean) gives a gap of at least $2m\eta$. When $\eta\le0.03$ the last row gives the stronger $40m\eta$. [First-level simplicity](First.md) already holds independently of these estimates.

These implications are proved for every `Frame`. [The basis construction](../TriangleSimplicity/Trio.lean), [the orthogonal decomposition](../TriangleSimplicity/Basis.lean) and [the change of variables](../TriangleSimplicity/Transplant.lean) reduce the reference calculation to [`Equi.Moments`](../TriangleSimplicity/Rotation.lean). In detail, write $w=r\Re F_{21}+t\Im F_{21}$ and let $P,Q$ be the top row of the displayed normalized matrix. The required identities are
```math
 \|w\|_2^2=\frac{3h}{8}(r^2+t^2),\qquad
 \int_E \nabla w^T C\nabla w=\frac{3h}{8}\left(P(r^2-t^2)+2Qrt\right).
```
The factor $3h/8$ includes the area $h/2$. The ground mode is normalized by its positive norm, so its mass integral need not be evaluated. With this wider estimate only grid rows whose lower slope is strictly below $1.478$ are used. [`reduced_count`](../TriangleSimplicity/Short.lean) checks that there are 147 such rows with 5,154 cells. Rows crossing the threshold are retained in full.
