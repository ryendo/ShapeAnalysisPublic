# Simultaneous spectral enclosures

Nearby eigenvalues can defeat a test that needs a separate comparison on each side of every rank. The [cluster checker](../ShapeAnalysis/Certificates/PolynomialCluster.lean) uses a common lower bound on the first level beyond the requested group. It counts eigenvalues inside open intervals by testing linear combinations of trial functions.

## A scalene triangle

Run the following command after building the library.

```sh
scripts/certify-triangle.sh --cluster --radius 0.001 12 3 2 0 0.7 1.875 0 0 > Cluster.lean
```

The [generated certificate](../Tests/Cluster.lean) uses three degree-12 Dirichlet polynomials on the triangle with vertices $(2,0),(7/10,15/8),(0,0)$. The affine lower bound on $\lambda_3$ is about $23.75$, below the true second level. The lower bound on $\lambda_4$ exceeds $31.0547$, enough to treat the first three levels together.

The table rounds the strict eigenvalue bounds outwards. The last column bounds the operator norm of the difference between the orthogonal projections in $L^2$ onto the polynomial line and the true eigenspace. Each of the three eigenspaces has dimension one.

| Rank | Lower bound | Upper bound | Projection error at most |
|---|---:|---:|---:|
| 1 | 12.264219734 | 12.264229931 | 0.0009257608 |
| 2 | 27.214308196 | 27.214322808 | 0.0027136649 |
| 3 | 29.974701784 | 29.977560661 | 0.0515163599 |

The declarations `Level2.checked` and `Line2.checked` give the second eigenvalue interval and the second projection estimate. The proof of the latter identifies the polynomial almost everywhere on the physical domain. It makes no choice of sign for the eigenfunction.

## Counting by inertia

Let $f_i$ be trial functions with weak loads $g_i$, as in the [single-polynomial method](temple.md#exact-moments). Use the real mass inner product and write $M_{ij}=(f_i,f_j)$, $E_{ij}=(g_i,f_j)$ and $W_{ij}=(g_i,g_j)$. The weak equations imply $E_{ij}=E_{ji}$. A common positive scaling makes all three matrices integral for the polynomial data.

For $a\lt b$, write $N_{\le}(a)$ and $N_{\lt}(b)$ for the spectral counts, with multiplicity. The [inertia theorem](../ShapeAnalysis/Certificates/ResidualIndex.lean) gives

```math
N_{\le}(a)+n_-(W-(a+b)E+abM)\le N_{<}(b)\,,
```

where $n_-$ counts strictly negative eigenvalues. Both endpoint eigenspaces are excluded.

To prove the inequality, take a negative subspace $D$ of the matrix. Let $U$ be the spectral space at or below $a$ and $B$ the mass space strictly below $b$. Write $f(c)=\sum_i c_i f_i$ and $g(c)=\sum_i c_i g_i$. Project $f(c)-u$ onto $B$ for $(u,c)\in U\times D$, identifying $u$ with its mass image. If the projection vanishes, then $v=f(c)-u$ is orthogonal to $B$. The spectral bounds on $u$ and $v$ give $(g(c),u)\le a\Vert u\Vert^2$ and $(g(c),v)\ge b\Vert v\Vert^2$. For the second bound one can first use any threshold below $b$ and pass to the supremum. The [paired residual identity](temple.md#a-sign-test-for-the-spectrum) now forces $c=0$. Then $u=0$ since $U$ maps injectively into $B$. Comparing dimensions proves the claim. The [abstract proof](../ShapeAnalysis/Spectrum/Temple.lean) allows the mass map to have a kernel outside these spectral subspaces.

Let $b\le\lambda_{n+1}$. To enclose $\lambda_k$ for $1\le k\le n$, it suffices to find at least $n+1-k$ negative directions for $(l,b)$ and at least $k$ for $(a,u)$, with $l\lt b$ and $a\lt u$. Indeed $N_{\le}(l)\le k-1$ and $N_{\lt}(u)\ge k$. Hence $l\lt\lambda_k\lt u$, even if several of the resulting intervals overlap.

The [generator](../scripts/cluster.jl) uses inverse iteration and mass orthogonalization to choose integer polynomials. It takes $a=-2^{24}b$ and searches for rational endpoints by bisection. Lean checks the polynomial loads, all upper triangular moment entries and each shifted LDL factorization. The proof uses neither floating-point orthogonality nor convergence of the search. An inadequate exterior estimate, a zero pivot or a poor trial space may prevent certification.

## Projection error

The [residual estimate](../ShapeAnalysis/Spectrum/Cluster.lean) uses the half-open window $(a,b]$. Let $a\lt\rho\lt b$, $d=\min(\rho-a,b-\rho)$ and let the residual at $\rho$ have mass dual norm at most $\varepsilon$ on the entire form domain. Write $u$ and $v$ for the components of the trial below or at $a$ and strictly above $b$, respectively. Testing the residual on $v-u$ gives

```math
d(\|u\|^2+\|v\|^2)\le\varepsilon\|v-u\|\,.
```

Orthogonality gives $\Vert u+v\Vert=\Vert v-u\Vert$, so the mass distance to the window is at most $\varepsilon/d$.

Suppose this bound holds for every mass-normalized trial in a space $A$ whose mass image has the same finite dimension as the window $B$. Identify $A$ with that image and write $P_A,P_B$ for the two orthogonal projections. The [projection theorem](../ShapeAnalysis/Spectrum/ProjectionGap.lean) gives $\Vert P_A-P_B\Vert\le\eta$ with $\eta=\varepsilon/d$.

For $\eta\lt1$, projection onto $B$ restricts to an injection on $A$ and hence a surjection. Given $y=P_B x$ with $x\in A$, one has $(1-\eta^2)\Vert x\Vert^2\le\Vert y\Vert^2$. Thus $(1-\eta^2)x$ approximates $y$ within $\eta\Vert y\Vert$. For $\eta\ge1$ the zero vector suffices. This proves the reverse estimate. The two terms of $P_A-P_B=P_A(I-P_B)-(I-P_A)P_B$ have orthogonal ranges. The forward estimate by duality bounds the first term on $B^\perp$, and the reverse estimate bounds the second on $B$. Orthogonality then gives the operator bound with the same constant.

For an isolated rank the generator verifies that the window has dimension one and equals the mass image of the weak eigenspace at that rank. It takes $\rho=E_{ii}/M_{ii}$ and checks the rational inequality

```math
W_{ii}-2\rho E_{ii}+\rho^2M_{ii}\le (\eta d)^2 M_{ii}\,.
```

This proves a projection estimate from the same diagonal moments. The generator omits this estimate if the levels are insufficiently separated, the shift lies outside the window or the bound reaches one.

## Independent vertex displacements

Let $p_i$ be the labelled vertices of the center triangle and $w_i$ its barycentric coordinates. For new vertices $p_i+h_i$ satisfying $\Vert h_i\Vert\le r_i$, the affine map $x\mapsto x+\sum_i w_i(x)h_i$ differs from the identity in its linear part by at most $\delta=\sum_i r_i\Vert\nabla w_i\Vert$. When $\delta\lt1$, the [vertex comparison](../ShapeAnalysis/Spectrum/VertexBounds.lean) transfers any center enclosure $[l,u]$ to

```math
\left[\frac{l}{(1+\delta)^2},\frac{u}{(1-\delta)^2}\right]\,.
```

The command uses a common radius, verifies rational upper bounds on the three gradient norms and checks the resulting distortion. For the example above the certified distortion bound is $0.001675463903$. Each vertex may move by at most $0.001$ in Euclidean norm, including irrational displacements. Throughout this family, `Cell.gap1`, `Cell.gap2` and `Cell.gap3` imply

```math
\lambda_2-\lambda_1>14.8179,\qquad
\lambda_3-\lambda_2>2.5687,\qquad
\lambda_4-\lambda_3>0.8727\,.
```

The first three eigenvalues therefore remain simple. The projection errors in the table apply at the center only.

The same family has $\lambda_2/\lambda_1\in[2.20417,2.23393]$ and $\lambda_3/\lambda_1\in[2.42775,2.46075]$. In particular, the maximum-norm distance from the right isosceles ratios $(2,13/5)$ exceeds $0.20417$. The theorem `Cell.exclude_reference` rules out a common measurement with componentwise error at most $0.1$ for both shapes. It compares the family with a reference shape. It leaves open whether different shapes within the family have different ratios.
