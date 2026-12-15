# Affine variation of an isolated Dirichlet level

**Abstract.** For a simple eigenvalue on a bounded open set, the first variation under an affine deformation is an integral of the unperturbed gradient. A relative spectral gap controls the quadratic remainder explicitly. The estimate also quantifies the error made by replacing the eigenfunction with a certified trial function.

For [second derivatives and splitting at multiple levels](second-variation.md), we use the inverse path $(I+tA)^{-1}\Omega$. Its velocity at zero has the opposite sign from that of the forward path $(I+tA)\Omega$ used here.

## 1. Spectral separation

Let $\lambda=\lambda_k(\Omega)$ on a bounded nonempty open set $\Omega\subset\mathbb R^d$. Choose a [real unit mode](../ShapeAnalysis/Spectrum/Isolation.lean#L19) $u$ with $\Vert u\Vert_2=1$. An [isolating window](../ShapeAnalysis/Spectrum/Isolation.lean#L12) satisfies $a\lt \lambda\lt b$, $N_{\le}(a)=k-1$ and $N_{\le}(b)=k$. These are [counts with multiplicity](semantics.md). Choose $0\lt \kappa\le1$ such that

```math
(1+\kappa)a\le(1-\kappa)\lambda,\qquad
(1+\kappa)\lambda\le(1-\kappa)b.
```

[Such a choice exists](../ShapeAnalysis/Variation/Affine.lean#L137) by strict separation. The size of $\kappa$ governs both the permitted deformation and the error constant.

## 2. Expansion on the moving domain

**Theorem 1.** Let $D=(I+A)\Omega+c$ and $12\Vert A\Vert \le\kappa$ in operator norm. Then

```math
\begin{aligned}
\lambda_k(D)&=\lambda-2\int_\Omega (A^\top\nabla u)\cdot\nabla u+\mathcal R(A),\\{}
|\mathcal R(A)|&\le (8+72/\kappa)\lambda\|A\|^2 .
\end{aligned}
```

The [Lean theorem](../ShapeAnalysis/Variation/Affine.lean#L97-L108) includes the hypotheses `iso`, `hu` and `gap` from the surrounding section. The affine equivalence `e` carries the actual domain onto $D$.

```lean
variable (iso : IsolatedLevel Ω k a b) (hu : UnitMode Ω k u)
  (gap : RelativeGap (level Ω k) a b κ)
include iso hu gap
```

```lean
theorem IsolatedLevel.affine_expansion (e : Euc d ≃ᴬ[ℝ] Euc d)
    (he : e '' (Ω.carrier : Set (Euc d)) = D.carrier)
    {A : Euc d →L[ℝ] Euc d} (hl : linear e = ContinuousLinearMap.id ℝ _ + A)
    (hr : 12 * ‖A‖ ≤ κ) :
    |level D k - level Ω k - affineRate u A| ≤
      (8 + 72/κ) * level Ω k * ‖A‖^2
```

**Proof.** Write $K=(I+A)^{-\top}$ and $r=\Vert A\Vert$. The [affine change of variables](../ShapeAnalysis/Analysis/AffineEnergy.lean) sends the Rayleigh quotient on $D$ to $\Vert K\nabla v\Vert_2^2/\Vert v\Vert_2^2$. Its Jacobian cancels. Translation has no effect.

Since $K+A^\top K=I$, one has $\Vert K\Vert \le2$ and $\Vert K-I\Vert \le2r$. The change of the energy bilinear form is bounded by $6r$ times the product of the original gradient norms. Splitting off the isolated mode in the [two min–max estimates](../ShapeAnalysis/Variation/SpectralBounds.lean#L101) absorbs the mixed terms using the two gaps. With $\varepsilon=6r$ this gives

```math
|\lambda_k(D)-\|K\nabla u\|_2^2|
\le 2\lambda\varepsilon^2/\kappa=72\lambda r^2/\kappa.
```

Expanding the squared norm and using $K-I+A^\top=A^\top(I-K)$ bounds the remaining error by $8r^2\Vert \nabla u\Vert_2^2$. Since $\Vert \nabla u\Vert_2^2=\lambda$, adding the estimates proves the theorem. $\square$

## 3. Rates from a trial function

The quadratic remainder proves [Fréchet differentiability at zero](../ShapeAnalysis/Variation/Affine.lean#L160). In the plane the shear $(x,y)\mapsto(x+ty,y)$ and vertical stretch $(x,y)\mapsto(x,(1+t)y)$ have respective derivatives

```math
-2\int_\Omega u_xu_y,\qquad -2\int_\Omega u_y^2 .
```

Suppose $\ell\le\lambda\le U$, a trial quotient is at most $U$ and the [mass projection error](cluster.md) is at most $\delta$ in operator norm. With unit mass and aligned signs, the squared gradient error is at most $U-\ell+2U\delta^2$. The [rate estimate](../ShapeAnalysis/Variation/RateError.lean) bounds the derivative error in any direction of norm at most one by $\eta$ provided

```math
\eta\ge0,\qquad 16U(U-\ell+2U\delta^2)\le\eta^2.
```

For polynomial data on a triangle, the [physical gradient](../ShapeAnalysis/Numerics/FEM/PolynomialGradient.lean) and the [rate checker](../ShapeAnalysis/Certificates/ShapeDerivative.lean) verify differentiation, both integrals, division by the trial mass and outward rounding. Run `lake build ShapeAnalysis.Variation.Affine ShapeAnalysis.Certificates.ShapeDerivative`.
