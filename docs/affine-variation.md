# Affine variation of isolated eigenvalues

## Moving the domain

Let $\Omega$ be a nonempty bounded open set in Euclidean space. Write $\lambda=\lambda_k(\Omega)$ and choose a real eigenfunction $u$ of unit mass. An [isolating window](../ShapeAnalysis/Spectrum/Isolation.lean) satisfies $a\lt\lambda\lt b$, with precisely $k-1$ levels at most $a$ and $k$ levels at most $b$. Choose $0\lt\kappa\leq 1$ so that

```math
(1+\kappa)a\leq(1-\kappa)\lambda,\qquad (1+\kappa)\lambda\leq(1-\kappa)b.
```

Such a choice exists for every isolating window. For an affine image $D$ with linear part $I+A$ and $12\Vert A\Vert\leq\kappa$, [`IsolatedLevel.affine_expansion`](../ShapeAnalysis/Variation/Affine.lean) proves

```math
\left|\lambda_k(D)-\lambda+2\langle A^*\nabla u,\nabla u\rangle_{L^2(\Omega)}\right|
\leq (8+72/\kappa)\lambda\|A\|^2.
```

The [affine pullback](../ShapeAnalysis/Analysis/AffineEnergy.lean) cancels the common volume factor in the Rayleigh quotient. The [min-max bounds](../ShapeAnalysis/Variation/SpectralBounds.lean) split off the isolated mode and absorb the cross terms using the two gaps. The argument requires neither a differentiable family of eigenfunctions nor a boundary trace of the normal derivative.

## From trial functions to derivatives

The [cluster calculation](cluster.md) supplies level bounds, the trial mass and energy, and an operator norm bound $\delta$ for the difference of the trial and exact mass projections. Suppose $l\leq\lambda\leq U$ and the trial quotient is at most $U$. After normalization and sign alignment, the squared gradient error is at most $U-l+2U\delta^2$. The [rate estimate](../ShapeAnalysis/Variation/RateError.lean) then bounds the error in the derivative in any direction of operator norm at most one by $\eta$ whenever

```math
\eta\geq 0,\qquad 16U(U-l+2U\delta^2)\leq\eta^2.
```

For the shear and vertical stretch, the two exact rates are $-2\int_T u_x u_y$ and $-2\int_T u_y^2$. The [polynomial gradient](../ShapeAnalysis/Numerics/FEM/PolynomialGradient.lean) represents both physical partial derivatives after clearing a common denominator. The [checker](../ShapeAnalysis/Certificates/ShapeDerivative.lean) verifies the coefficients, the two Gram integrals, the normalization by the trial mass and the outward rounding of the rates.
