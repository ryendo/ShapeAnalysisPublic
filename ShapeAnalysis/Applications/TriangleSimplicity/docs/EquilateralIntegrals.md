# Exact integration of the doublet

[`Equi.moments`](../TriangleSimplicity/EquiGap.lean) proves the mass and anisotropy formulas for the two modes used in the perturbation estimate. Only four evaluations of the same rational quadratic forms are needed. No integration routine or numerical eigenvector is trusted.

## Plane waves

Use coordinates $X=t/2+s$, $Y=ht$ with $h=\sqrt3/2$ and $k=2\pi/3$. The [slicing identity](../TriangleSimplicity/EquiIntegral.lean) is
```math
 \int_E f = h\int_0^1 \int_0^{1-t} f(t/2+s,ht)\,ds\,dt.
```
Write $W_{uv}=\exp(ik(us+vt))$, $Z_{uv}=\int_E W_{uv}$ and $J_n=\int_0^1 \exp(iknt)\thinspace dt$. With $\omega=e^{ik}$, [the fundamental theorem of calculus](../TriangleSimplicity/EquiWave.lean) gives
```math
 ikn J_n=\omega^n-1,\qquad
 iku Z_{uv}=h(\omega^u J_{v-u}-J_v),\qquad
 ikv Z_{0v}=h(J_v-1).
```
The last equality handles the zero horizontal frequency. The fully constant wave has $Z_{00}=h/2$.

The [six terms](../TriangleSimplicity/EquiSignal.lean) of $F_{21}$ have frequencies
```math
 (4,5),\ (-5,-4),\ (1,-4),\ (1,5),\ (-5,-1),\ (4,-1)
```
and alternating coefficients $i/2,-i/2,\ldots$. All pairs are congruent to $(1,2)$ modulo $3$. For **differences** of two frequencies, the real part of $Z$ vanishes except on the diagonal, as proved in [`diff_real`](../TriangleSimplicity/EquiRoots.lean). For **sums** $(u,v)$ neither $u$, $v$ nor $v-u$ can vanish. [`plus`](../TriangleSimplicity/EquiKernel.lean) gives
```math
 k^2 Z_{uv}=h(U+i h V),\qquad
 U=-\frac{3}{2uv},\qquad V=-\frac{u+v}{uv(v-u)} .
```

## Four finite calculations

For a real integer weight vector $w$ and a common complex coefficient $d$, put $B=\sum_j w_j\Re(dW_j)$. Let $R_{ij},S_{ij}$ be $U,V$ at the sum of frequencies $i,j$ and let $D_{ij}$ indicate equality of frequencies. The [Gram identity](../TriangleSimplicity/EquiGram.lean) uses $2\Re z\Re w=\Re(zw+z\bar w)$. [Summation](../TriangleSimplicity/EquiSums.lean) gives
```math
 2k^2\int_E B^2
 = h\left((\Re(d)^2-\Im(d)^2)w^TRw-2h\Re(d)\Im(d)w^TSw
         +\frac12 k^2|d|^2 w^TDw\right).
```

The following are [kernel-checked rational equalities](../TriangleSimplicity/EquiCert.lean). Write $\sigma=(1,-1,1,-1,1,-1)$ and take all multiplications in the first column componentwise.

| Weights | $w^TRw$ | $w^TSw$ | $w^TDw$ |
| --- | ---: | ---: | ---: |
| $\sigma$ | 0 | 0 | 6 |
| $\sigma u$ | $19683/800$ | $-19683/400$ | 84 |
| $\sigma(2v-u)$ | $-59049/800$ | $59049/400$ | 252 |
| $2\sigma v$ | $19683/200$ | $19683/100$ | 336 |

For $r\Re F_{21}+t\Im F_{21}$ the first row uses $d=(r-it)i/2$. The other rows use $ikd$ and give the squared norms of $\partial_X$, $2h\partial_Y$ and $\partial_X+2h\partial_Y$ applied to that function. [`EquiBridge`](../TriangleSimplicity/EquiBridge.lean) identifies the derivatives with the actual weak gradients almost everywhere. Polarization recovers the mixed term. The two moment identities then give [the quantitative gap](../TriangleSimplicity/EquiGap.lean) for the full sector.
