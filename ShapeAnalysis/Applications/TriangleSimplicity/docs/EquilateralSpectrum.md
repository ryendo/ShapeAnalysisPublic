# The first four Dirichlet levels on the unit equilateral triangle

[`Equi.levels`](../TriangleSimplicity/EquiSpectrum.lean) proves
```math
  \lambda_1=\frac{16\pi^2}{3},\qquad
  \lambda_2=\lambda_3=\frac{112\pi^2}{9},\qquad
  \lambda_4=\frac{64\pi^2}{3}.
```
The second eigenspace has real dimension two. For the perturbation argument, the useful assertion is [`Equi.complement`](../TriangleSimplicity/EquiBound.lean). It bounds the Dirichlet energy from below by $64\pi^2/3$ times the squared mass norm for every $H^1_0$ function orthogonal to the three explicit low modes.

## Coordinates on the closed triangle

Let $h=\sqrt{3}/2$, $z=2\pi X/3$, $w=\pi Y/h$ and
```math
 A=z+w,\qquad B=z-w,\qquad C=-2z,\qquad
 T=e^{iA}+e^{iB}+e^{iC}.
```
[The barycentric inequalities](../TriangleSimplicity/Chamber.lean) give $C\le B\le A\le C+2\pi$ on the closed triangle and $A+B+C=0$. The three phases are roots of
```math
 u^3-Tu^2+\overline{T}u-1=0.
```

The trace $T$ [separates points](../TriangleSimplicity/Phase.lean). Suppose two points have equal traces and $C_y\lt C_x$. The phase of $C_y$ equals one of the three phases at $x$. Each angle at $x$ strictly exceeds $C_y$, so $C_y+2\pi\le A_x$. Hence $A_y\le A_x$ and the zero sums give $C_x\le B_x\lt B_y$. The angle $C_x$ lies strictly between $C_y$ and $B_y$, and $C_x+2\pi\gt A_y$. Its phase cannot equal any phase at $y$, a contradiction. Interchanging the two points gives $C_x=C_y$. The remaining two phases sum to $2e^{iz}\cos w$, which determines $w$ on $[0,\pi]$.

## A total family in the Dirichlet space

Write $M_{mn}(a,b)=e^{i(ma-nb)}$ and put
```math
 F_{mn}=\frac i2\sum_{(a,b)\in\{(A,C),(B,A),(C,B)\}}
 \bigl(M_{mn}(a,b)-M_{mn}(b,a)\bigr).
```
The [multiplication rule](../TriangleSimplicity/Alternant.lean) for positive indices is
```math
 TF_{mn}=F_{m+1,n}+F_{m-1,n+1}+F_{m,n-1}.
```
Conjugation exchanges the indices. A zero index makes the function vanish, and
```math
 F_{11}=4\sin w\,\sin((3z+w)/2)\,\sin((3z-w)/2)
```
is positive in the interior and zero on the boundary. The two recurrences give a [smooth factorization](../TriangleSimplicity/Quotient.lean) of every $F_{mn}$ by $F_{11}$ by induction on $m+n$. ShapeAnalysis realizes the real and imaginary parts as elements of $H^1_0$. The [classical equation](../TriangleSimplicity/Helmholtz.lean) for a sum of plane waves gives the [weak equation](../TriangleSimplicity/EquiState.lean) at $16\pi^2(m^2+mn+n^2)/9$.

The real span is stable under multiplication by the real and imaginary parts of $T$. By Stone–Weierstrass, every continuous function on the closed triangle multiplied by $F_{11}$ is in the uniform closure of this span. This includes the compactly supported smooth test functions, since their quotient by $F_{11}$ extends continuously by zero. [`Equi.total`](../TriangleSimplicity/Dense.lean) gives totality in the actual $L^2$ space.

## Counting only the modes that matter

For a function orthogonal to all modes of frequency below $L$, suppose its Rayleigh quotient is $l\lt L$. Project its value onto the mass spectral band through $l$. The projection is orthogonal to every mode in the band by hypothesis, and to all higher modes by the weak equations. Totality forces the projection to vanish. ShapeAnalysis gives a strict lower bound above $l$ on that orthogonal complement, a contradiction.

Below $64\pi^2/3$ the only possible positive pairs are $(1,1),(1,2),(2,1)$. Conjugation leaves at most three real vectors, so min–max gives the fourth-level lower bound. For the reverse inequalities [two interior evaluations](../TriangleSimplicity/EquiRank.lean) show that the real and imaginary parts of $F_{21}=TF_{11}$ are independent. Also $F_{22}(x)=F_{11}(2x)$ is nonzero at a suitable interior point. The jumps of the counting function at the three distinct frequencies now determine the first four levels. This argument requires no orthogonality calculation within a multiple eigenspace.
