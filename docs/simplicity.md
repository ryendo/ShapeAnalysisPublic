# Simplicity of the second Dirichlet eigenvalue of a triangle

**Abstract.** The first three Dirichlet levels of a non-equilateral triangle are strictly separated. We describe the quantitative upper gap and the interpolation argument that turns five rational matrix tests into a uniform estimate over a two-parameter family.

## 1. Statement

Let $T$ be the interior of a nondegenerate planar triangle. Number the Dirichlet eigenvalues from one, with multiplicity, and write

```math
E_\lambda(T)=
\left\{u\in H_0^1(T):
\int_T\nabla u\cdot\nabla v=\lambda\int_Tuv
\quad\text{for all }v\in H_0^1(T)\right\}.
```

**Theorem 1.** If $T$ is non-equilateral, then

```math
\dim_{\mathbb R} E_{\lambda_2(T)}(T)=1
\quad\Longleftrightarrow\quad
\lambda_1(T)<\lambda_2(T)<\lambda_3(T),
```

and both assertions hold. The [equivalence](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Spectrum.lean#L18) uses multiplicities. For an [equilateral triangle](../ShapeAnalysis/Applications/TriangleSimplicity/docs/EquilateralSpectrum.md), the second and third levels coincide.

[Formal theorem and proof term](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Theorem.lean)

```lean
theorem second_dirichlet_eigenvalue_is_simple (T : Triangle) (h : ¬ T.Equilateral) :
    Module.finrank ℝ (variationalEigenspace (SpecGeo.problem (domain T)) (eigenvalue T 2)) = 1 :=
  Moments.main Moments.pentagon T h
```

## 2. Normalization and separation

A similarity of scale $c$ multiplies all levels by $c^{-2}$. Choose a longest side as the unit base and place the apex at $(x,y)$ with $x\ge1/2$, $y\gt 0$ and $x^2+y^2\le1$. These are the [chart coordinates](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Geometry.lean). For this normalized triangle, [`normalized_gap`](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Theorem.lean#L8) gives

```math
(2y)^{4/3}(\lambda_3-\lambda_2)\ge\frac14-\frac{y^2}{3}>0.
```

Indeed $y^2\le1-x^2\le3/4$, with equality only in the equilateral case.

**The first gap.** A [sign argument](../ShapeAnalysis/Applications/TriangleSimplicity/docs/First.md) proves that any nonzero minimizer of the Rayleigh quotient has one sign. Its key estimate controls the variance of $\operatorname{arsinh}(kf)$ on an inner triangle for smooth approximants $f$ to a minimizer. If both signs persisted on subsets of positive measure, the variance would grow without bound as $k\to\infty$. A two-dimensional minimizing space would contain a nonzero vector of integral zero, contradicting the sign conclusion. Hence $\lambda_1\lt\lambda_2$.

**The upper gap at small heights.** If $y\le0.3247$, a [transverse estimate and two trial functions](../ShapeAnalysis/Applications/TriangleSimplicity/docs/Bands.md) separate the levels after subtracting the leading transverse energy. With $d=(2y)^{2/3}$ this gives $d^2(\lambda_3-\lambda_2)\ge0.4$, sufficient for the stated estimate.

**The upper gap near the equilateral point.** For $y^2+(x-0.75)^2\ge0.6625$, transport the energy to the equilateral triangle. Set

§§§math
D=y^2+(x-1/2)^2+3/4,\qquad m=D/(2y^2),\qquad
\eta=\sqrt{1-3y^2/D^2}.
§§§

The [geometric bound](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/MomentPolygon.lean#L77) gives $0\lt\eta\le1/7$ away from the equilateral point. Write $L$ for the double second level on the equilateral reference triangle. Splitting off its two-dimensional eigenspace, the [perturbed energy estimates](../ShapeAnalysis/Applications/TriangleSimplicity/docs/Equilateral.md) give

§§§math
\lambda_2\le m(L-17\eta)<m(L-15\eta)\le\lambda_3.
§§§

The [combined estimate](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/MomentPolygon.lean#L95) converts the lower bound $2m\eta$ into the stated height bound. The remaining region admits a direct interpolation proof.

## 3. Five tests for the intermediate region

Suppose $y\gt 0.3247$ and $y^2+(x-0.75)^2\le0.6625$. Set $Z=x^2+y^2$. Pulling back by $(u,v)\mapsto(u+xv,yv)$ to $D=\lbrace u,v\gt 0,\ u+v\lt 1\rbrace$ gives the scaled energy and threshold

```math
E_{x,Z}(w)=\int_D\left(Zw_u^2-2xw_uw_v+w_v^2\right),\qquad
M(w)=\int_D w^2,\qquad
\tau=75.75+80(Z-1.5x).
```

The physical Rayleigh quotient is $E_{x,Z}/(y^2M)$. On a fixed two-dimensional space $U$ and the kernel of a fixed linear map $L:H_0^1(D)\to\mathbb R^2$, [five exact tests](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/MomentCertified.lean) prove

```math
E_{x,Z}(w)\le(\tau-1/20)M(w)\quad(w\in U),\qquad
E_{x,Z}(w)\ge\tau M(w)\quad(w\in\ker L).
```

**Proof of the uniform estimate.** For fixed $w$, each inequality is affine in $(x,Z)$. The five tested points are the vertices of a [polygon containing the parameter region](../ShapeAnalysis/Applications/TriangleSimplicity/docs/Moments.md). Convex interpolation preserves both inequalities. Every three-dimensional trial space meets $\ker L$ nontrivially. Applying min–max once to $U$ and once to that intersection yields

```math
y^2\lambda_2\le\tau-1/20<\tau\le y^2\lambda_3.
```

This polygon lies in parameter space. The physical domain throughout this argument is a triangle. $\square$

## References and verification

The formal proof is optimized for Lean. Its interpolation and certificate arguments differ in detail from the published analyses by R. Endo and X. Liu, *The second Dirichlet eigenvalue is simple on every non-equilateral triangle*.

1. [Part I. Nearly degenerate triangles](https://doi.org/10.1016/j.jde.2025.113629), *Journal of Differential Equations* **447** (2025), 113629.
2. [Part II. Nearly equilateral triangles](https://doi.org/10.1007/s00211-026-01539-1), *Numerische Mathematik* **158** (2026), 1015–1047.

Run `lake build TriangleSimplicity`. See the [semantic guide](semantics.md) for the weak eigenspace and the [application](../ShapeAnalysis/Applications/TriangleSimplicity) for the complete proof.
