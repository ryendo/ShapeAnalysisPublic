# Simplicity of the first level on every triangle

[`First.gap` and `First.simple`](../TriangleSimplicity/First.lean) prove the strict gap $\lambda_1\lt\lambda_2$ and one-dimensionality of the real first eigenspace. This includes the equilateral triangle. The proof takes place in the graph closure of compactly supported smooth functions. It uses neither interior regularity of eigenfunctions nor a strong maximum principle.

Let $Q(v)=\int_T|\nabla v|^2-\lambda_1\int_T v^2$. Fix an inner triangle $K$ by requiring each barycentric coordinate to exceed $r\gt0$, and choose a smooth cutoff $g$ supported in $T$ with $g=1$ on $K$.

## An estimate for a smooth test function

For $f\in C^\infty_c(T)$ and $\varepsilon\gt0$ introduce the admissible competitor

```math
w_\varepsilon=\sqrt{f^2+g^2+\varepsilon^2}-\varepsilon.
```

Cauchy–Schwarz gives $|\nabla w_\varepsilon|^2\le|\nabla f|^2+|\nabla g|^2$. On $K$ the second summand vanishes and we have the stronger estimate

```math
|\nabla w_\varepsilon|^2+|\nabla\operatorname{arsinh} f|^2\le |\nabla f|^2.
```

Indeed the two coefficients of $|\nabla f|^2$ on the left are $f^2/(1+f^2+\varepsilon^2)$ and $1/(1+f^2)$. Use $f^2\le(1+\varepsilon)w_\varepsilon^2+\varepsilon$ and $Q(w_\varepsilon)\ge0$. Sending $\varepsilon$ to zero in the resulting scalar inequality proves

```math
\int_K |\nabla\operatorname{arsinh} f|^2
\le Q(f)+\int_T|\nabla g|^2 .
```

This is [`log_energy`](../TriangleSimplicity/FirstEnergy.lean). By the convex-cell Poincaré inequality, [the variance](../TriangleSimplicity/FirstInterior.lean) on $K$ is uniformly bounded whenever $Q(f)\le1$.

## A minimizer has one sign

Take a variational minimizer $u$ and smooth approximants $f_n$ converging in the graph norm and, after passage to a subsequence, almost everywhere. For every fixed real $k$, $Q(kf_n)\to0$. The same variance bound thus applies to $\operatorname{arsinh}(kf_n)$ for all sufficiently large $n$.

If both signs of $u$ occur on sets of positive measure, there exist an inner triangle $K$, numbers $p,q\gt0$ and measurable subsets $P,N\subset K$ of positive measure such that eventually $f_n\gt p$ on $P$ and $f_n\lt-q$ on $N$. [`persistent`](../TriangleSimplicity/FirstSign.lean) obtains these sets by a countable union over the margin and the tail index.

For $k\gt0$ and any center $a\le0$, the squared deviation integrated over $P$ is at least $|P|\operatorname{arsinh}(kp)^2$. For $a\ge0$ the corresponding bound on $N$ is $|N|\operatorname{arsinh}(kq)^2$. Choose $k$ so both exceed the variance bound, and only then choose $n$ in the required tail. This is impossible for the mean on $K$.

## Strict separation

A one-signed minimizer with zero integral vanishes almost everywhere, hence vanishes in the Sobolev graph by injectivity. If $\lambda_1=\lambda_2$, take an attained two-dimensional second-level trial space. The integral has a nonzero vector in its kernel on this space. Its Rayleigh quotient is minimal, contradicting the preceding result. The jump of the counting function now gives multiplicity one. In particular, [`simple_iff_upper_gap`](../TriangleSimplicity/First.lean) reduces simplicity at the second level to $\lambda_2\lt\lambda_3$ alone.
