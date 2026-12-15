# An affine threshold on a pentagon

[Normalize](../TriangleSimplicity/Geometry.lean) the base to $[0,1]$ and write $(x,y)$ for the apex, with $x\ge 1/2$, $y\gt0$ and $x^2+y^2\le1$. We exclude the equilateral point. The [strip argument](Bands.md) covers $y\le0.3247$. For larger heights a single circle separates the two remaining arguments.

## Why the circle appears

Write $D=\lbrace(u,v):u,v\gt0,\ u+v\lt1\rbrace$. The map $(u,v)\mapsto(u+xv,yv)$ takes $D$ onto the open physical triangle. Define $Y=y^2$, $Z=x^2+Y$ and
```math
A=\begin{pmatrix}Z&-x\\-x&1\end{pmatrix},\qquad
E_A(w)=\int_D \nabla w^\top A\nabla w,\qquad M(w)=\int_D w^2.
```
The Rayleigh quotient on the physical triangle is $E_A(w)/(Y M(w))$. The form $E_A$ is affine in $(x,Z)$.

Choose a threshold affine in the same variables,
```math
\tau=75.75+80(Z-1.5x)=30.75+80\bigl(Y+(x-0.75)^2\bigr).
```
Its level lines in $(x,Z)$ correspond to circles in $(x,y)$. On the side $Z\le 1.5x+0.1$, [the proof](../TriangleSimplicity/MomentPolygon.lean) uses the pentagon
```math
 0.5\le x\le0.95,\qquad
 \max(1.2x-0.255,1.7x-0.6175)\le Z\le1.5x+0.1.
```
Indeed, $y\gt0.3247$ gives $Y\gt0.105$ and $x\lt0.95$. The two lower lines are tangent to $x^2+0.105$ at $0.6$ and $0.85$. The pentagon extends beyond the normalized region. All five vertices have $Z\gt x^2$.

| $x$ | $Z$ | $20\tau$ |
| --- | --- | --- |
| 0.5 | 0.345 | 867 |
| 0.725 | 0.615 | 759 |
| 0.95 | 0.9975 | 831 |
| 0.95 | 1.525 | 1675 |
| 0.5 | 0.85 | 1675 |

Fix one two-dimensional trial space $U$ and one linear map $\ell:H^1_0(D)\to\mathbb R^2$. [At every vertex](../TriangleSimplicity/MomentCertified.lean) the same spaces satisfy
```math
 E_A(w)\le(\tau-1/20)M(w)\quad(w\in U),\qquad
 E_A(w)\ge\tau M(w)\quad(w\in\ker\ell).
```
For each fixed $w$ both inequalities are affine. Interpolate along the top and bottom edges, then vertically. Min–max now gives [explicit bounds](../TriangleSimplicity/Theorem.lean) throughout the indicated region,
```math
 \lambda_2\le 80+\frac{30.7+80(x-0.75)^2}{Y}
 <80+\frac{30.75+80(x-0.75)^2}{Y}\le\lambda_3.
```

## The complementary region

When $Z\ge 1.5x+0.1$, normalization gives $x\le0.6$. Put $D_0=Z-x+1$. The factorization
```math
49Y-16D_0^2=(0.6-x)(53x-24.1)+(Z-1.5x-0.1)(15.4+8x-16Z)
```
has nonnegative terms since $0.5\le x\le0.6$ and $Z\le1$. Thus the strain $\sqrt{1-3Y/D_0^2}$ is at most $1/7$, with equality at $(x,Z)=(0.6,1)$. Since $1/7\lt0.158$, the [equilateral splitting estimate](Equilateral.md) applies. The strain is positive away from the equilateral point.

## One height bound

Put $d=(2y)^{2/3}$ and $G=\lambda_3-\lambda_2$. We claim that
```math
 d^2G\ge \frac14-\frac{Y}{3}>0.
```
The strict sign follows from $Y\le1-x^2\le3/4$ since equality forces the equilateral point. The [strip bound](Bands.md) gives $d^2G\ge0.4$. On the pentagon, $YG\ge1/20$ gives $d^2G\ge1/(5d)$ because $d^3=4Y$. The required comparison is the identity
```math
 12d\left(\frac{1}{5d}-\frac14+\frac{Y}{3}\right)
 =d^4-3d+\frac{12}{5}
 =(d^2-1)^2+2(d-3/4)^2+\frac{11}{40}.
```
In the complementary region put $u=x-1/2$. [The doublet estimate](../TriangleSimplicity/Doublet.lean) gives
```math
 YG\ge\sqrt{(Y+u^2-3/4)^2+3u^2}\ge 3/4-Y.
```
Indeed, subtracting $(3/4-Y)^2$ from the radicand gives $u^2(2Y+u^2+3/2)$. Now $d^2G=4YG/d$ and $d\le2$, which suffices. The [Lean proof](../TriangleSimplicity/MomentPolygon.lean) deduces the strict gap from this common inequality.

## A polynomial tail estimate

Let $\mathcal P_n$ be the polynomials on $D$ of total degree at most $n$, let $P_n$ be the orthogonal projection in $L^2(D)$, and set $\mathcal P_{-1}=0$. Apply projections componentwise to vector fields. For $z=(u,v)^\top$ define
```math
 B(z)=\operatorname{diag}(u,v)-zz^\top,\qquad
 Lq=-\operatorname{div}(B\nabla q).
```
On each edge $B$ annihilates a normal vector, so integration by parts shows that $L$ is symmetric on polynomials. On a monomial of total degree $n=i+j$,
```math
 L(u^iv^j)=n(n+2)u^iv^j-i^2u^{i-1}v^j-j^2u^iv^{j-1},
```
where a term with zero prefactor is omitted. Consequently $L$ preserves $\mathcal P_n$, and on $\mathcal P_n\ominus\mathcal P_{n-1}$ it acts by $n(n+2)$. Indeed, the difference from this scalar lies both in $\mathcal P_{n-1}$ and in its orthogonal complement.

Fix $r=10$. Put $g=(1-P_{r-1})\nabla w$ and $q=(P_N-P_r)w$ for $N\gt r$. For a vector polynomial $h$ of degree at most $r-1$, the polynomial $\operatorname{div}(Bh)$ has degree at most $r$. Hence $\int_D h^\top B\nabla q=0$. For $w\in H^1_0(D)$, integration by parts and orthogonality give
```math
 \int_D g^\top B\nabla q=\int_D wLq=\int_D qLq=\int_D \nabla q^\top B\nabla q.
```
The matrix $B$ is the covariance of the random vector taking the three reference vertices with probabilities $1-u-v,u,v$. Expanding the nonnegative integral of $(g-\nabla q)^\top B(g-\nabla q)$ yields
```math
 (r+1)(r+3)\|q\|^2\le\int_D g^\top B g.
```
Polynomials are dense in $L^2(D)$ by uniform approximation on the closed simplex and density of continuous functions. We may therefore let $N$ tend to infinity.

For a fixed vector $\xi$, the variance $\xi^\top B\xi$ is bounded by one quarter of the squared range of the three scalar values $0,\xi_1,\xi_2$. This follows by subtracting the midpoint of the range before taking the mean square. With $H=\max(1,Z)$ the squared range is bounded by $H\xi^\top A\xi/Y$. To see this, apply Cauchy–Schwarz in the $A$ metric to the three differences. The three squared dual lengths are $1/Y,Z/Y,(Z+1-2x)/Y$, and $x\ge1/2$. We have proved
```math
 R\|(1-P_r)w\|^2\le E_A(w)-E_{r-1}(w),\qquad
 R=\frac{4(r+1)(r+3)Y}{H},
```
where $E_n(w)=\int_D (P_n\nabla w)^\top A(P_n\nabla w)$. The subtraction on the right uses the fact that $A$ is constant. The same observation gives $E_{r+1}(w)\le E_A(w)$. Thus for $0\lt\tau\lt R$,
```math
 E_A(w)-\tau M(w)\ge
 \frac{\tau}{R} E_{r-1}(w)+
 \left(1-\frac{\tau}{R}\right) E_{r+1}(w)-\tau\|P_r w\|^2. \tag{1}
```

The Lean proof of (1) is [Moments.lower](../TriangleSimplicity/MomentEstimate.lean). It uses [monomial integrals](../TriangleSimplicity/MomentIntegral.lean), [Green identities](../TriangleSimplicity/MomentGreen.lean), [polynomial eigenspaces](../TriangleSimplicity/MomentLayers.lean), [the pointwise covariance estimate](../TriangleSimplicity/MomentVariance.lean) and [the projection limit](../TriangleSimplicity/MomentTail.lean). The [weak derivative identities](../TriangleSimplicity/MomentWeak.lean) apply to the whole Dirichlet space. For compatibility with the earlier transplantation, Lean integrates on the equilateral chart. Relative to $D$, each integral acquires the same positive factor $\sqrt3/2$.

## Exact data and arithmetic

All indices $(i,j)$ are ordered by increasing total degree and then by increasing $i$. For the monomial column $p_n$, let $G_n=\int_D p_np_n^\top$. The integral of $u^iv^j$ is $i!j!/(i+j+2)!$ by successive integration. Write $m=\int_D p_r w$ and let $D_n^1,D_n^2$ be the matrices of the derivatives of $p_n$ in the $p_r$ column, for $n=r-1,r+1$. The moments of $\partial_k w$ against $p_n$ equal $-D_n^k m$, since the trace of $w$ vanishes. It follows that
```math
 \|P_r w\|^2=m^\top G_r^{-1}m,\qquad
 E_n(w)=m^\top F_n m,\qquad
 F_n=\sum_{i,j=1}^2 A_{ij}(D_n^i)^\top G_n^{-1}D_n^j.
```

[The data](../evidence/MomentData.json) specify two rows $C$ of 66 integers, two rows $U_0$ of 15 integers and five integers $t$ in the order of the vertices above. Take $\ell(w)=Cm$ and $\tau=t/20$. The lower check is positive definiteness of
```math
 (\tau/R) F_9+(1-\tau/R)F_{11}
    -\tau G_{10}^{-1}+C^\top C/10^8 .
```
The last term drops out on $\ker\ell$, proving the lower estimate by (1). For the upper check, use the two entries of $u v (1-u-v)\thinspace U_0 p_4$. They vanish on all three sides and belong to $H^1_0(D)$. The $2\times2$ matrix of $(\tau-1/20)M-E_A$ on these two functions is positive definite. This also proves their linear independence.

[The checker](../scripts/moments.py) scales the coordinates by $S=1000$. For $X=Sx,\ J=S^2Y$ set $r_0=20\cdot572 J$ and $z_0=t\max(S^2,X^2+J)$. The ratio $z_0/r_0$ is exactly $\tau/R$. The checker multiplies the lower matrix by $20\cdot10^8 r_0 S^2$ and the upper matrix by $S^2\cdot16!$. It verifies each inverse by exact multiplication. The positive definiteness test checks symmetry and uses fraction-free elimination. The nonzero pivots are the successive leading principal determinants by the determinantal identity for a Schur complement. All divisions in this test have zero remainder. The data, including each threshold, are integers.

Run the following with Python 3 in the application directory (`ShapeAnalysis/Applications/TriangleSimplicity`).

```sh
python3 scripts/moments.py | diff -u evidence/Moments.txt -
```

## Kernel checks

[The variational lower bound](../TriangleSimplicity/MomentLower.lean) uses three integer Gram identities and five positive semidefinite matrices. Write $l_n=(2n+2)!$. For $n=9,10,11$ the checked equation is
```math
  (l_n G_n)J_n^\top=l_n I.
```
The matrix sizes are 55, 66 and 78. The [duality proof](../TriangleSimplicity/MomentInverse.lean) identifies the corresponding quadratic forms with squared projection norms. The [derivative calculation](../TriangleSimplicity/MomentDirection.lean) uses the weak integration by parts formula to shift each index.

For an integer lower matrix $M$ as scaled above, put $s=10^{30}$ and $d=10^{10}$. The [exporter](../scripts/moment_factors.py) rounds an approximate Cholesky factor of $s^2(M-dI)$ to an integer matrix $F$. Lean verifies
```math
  100 |s^2(M_{ij}-d\delta_{ij})-(FF^\top)_{ij}|\le ds^2
```
for every ordered pair of indices. Since $2|z_i z_j|\le z_i^2+z_j^2$, the absolute error in the quadratic form is at most $66ds^2\Vert z\Vert^2/100$. Adding back the diagonal dominates this error. [The proof](../TriangleSimplicity/MomentPositive.lean) needs only nonnegativity. It uses no property of the rounding procedure.

[The kernel checker](../TriangleSimplicity/MomentCheck.lean) identifies each row with its values on the ordered list of monomials. A recursive dot product on lists then computes both the inverse identities and the residuals. The lemma `zipdot_map` proves agreement with the indexed sum. Groups of at most five rows keep each kernel reduction small. The proof joins these groups by concatenation.

For the upper bound, [the boundary proof](../TriangleSimplicity/MomentTrial.lean) constructs elements of the weak Dirichlet space from the cubic bubble. [Exact products](../TriangleSimplicity/MomentProducts.lean) evaluate all required inner products. The [upper check](../TriangleSimplicity/MomentEntries.lean) uses the same integer scaling as the Python calculation. A positive first diagonal and positive determinant prove [strict positivity](../TriangleSimplicity/MomentUpper.lean) on nonzero coefficient vectors. [The same injection](../TriangleSimplicity/MomentCertified.lean) works on the entire pentagon.

To compare the ten generated Lean files against a new run of the exporter, use `python3 scripts/moment_factors.py --check`. Only the Lean files are needed to verify the theorem.
