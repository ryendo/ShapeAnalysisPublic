# A mathematical guide to the Lean statements

This guide traces the [worked problems](../README.md#library-map) back to their definitions. The Lean excerpts give the declarations or their initial lines, with proof bodies omitted. Follow each source link for the surrounding variables, type classes and proofs. The [API index](api.md) covers the wider library.

**Environment.** The project depends on [Lean 4.33.1](../lean-toolchain) and [mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The [Lake configuration](../lakefile.toml) and [manifest](../lake-manifest.json) fix the revision. [SpecGeo](../SpecGeo) and the required [Intval2Lean modules](../vendor/intval2lean) are in this repository. Julia searches for certificates. Checking the committed proofs only requires the Lean build.

| Question | First declaration to inspect | Mathematical argument |
|---|---|---|
| What does the finite matrix bound? | [`ritz_second`](../ShapeAnalysis/Applications/Pentagon/Projection.lean#L17) | [Projection](polygon.md) |
| What bounds the true levels? | [`laplacian_bounds`](../ShapeAnalysis/Applications/Pentagon.lean) | [Inertia and spectral counts](enclosures.md) |
| How is simplicity expressed? | [`simple_iff`](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Spectrum.lean#L18) | [Triangle gaps](simplicity.md) |
| What happens at a crossing? | [`splitting` and `splitting_left`](../ShapeAnalysis/Variation/Splitting.lean) | [Ordered splitting](second-variation.md#2-ordered-splitting) |
| What controls the second derivative? | [`simple_second`](../ShapeAnalysis/Variation/Simple.lean) | [Second differences and rounding](second-variation.md#4-certified-second-differences) |
| When can a level be differentiated? | [`affine_expansion`](../ShapeAnalysis/Variation/Affine.lean#L97-L108) | [Affine variation](affine-variation.md) |
| Which shapes compete for the minimum? | [`fixed_iff`](../ShapeAnalysis/Optimization/FixedArea.lean) | [Right triangles](right-minimum.md) |
| Which shapes count as identical? | [`unordered`](../ShapeAnalysis/Applications/Rectangles.lean) | [Rectangles](rectangles.md) |

## 1. Domains and boundary conditions

A [Euclidean domain](../SpecGeo/Forms.lean#L56-L65) is a bounded, nonempty open subset of $\mathbb R^d$ with $d\gt 0$. Its measure is Lebesgue measure restricted to that subset. Connectedness and a Lipschitz boundary are absent from this definition.

```lean
structure EuclideanDomain (d : ℕ) where
  positive_dim : 0 < d
  carrier : TopologicalSpace.Opens (Euc d)
  nonempty_carrier : (carrier : Set (Euc d)).Nonempty
  isBounded_carrier : Bornology.IsBounded (carrier : Set (Euc d))
```

For [triangles](../ShapeAnalysis/Geometry/Triangle.lean#L14-L26), mathlib's `Affine.Triangle` supplies three affinely independent vertices. The domain is the interior of their convex hull. In the [pentagon](../ShapeAnalysis/Applications/Pentagon/Domain.lean#L16-L62), $X=x-y/4$ and $Y=y$. The five strict inequalities select the open set. The triangle `Pentagon.T` is a larger comparison domain.

```lean
def region : Set Plane := interior (convexHull ℝ (range T.points))
```

```lean
def region := {z : Plane | 0 < X z ∧ 0 < Y z ∧ X z + Y z < 4 ∧ X z < 3 ∧ Y z < 3}
```

**Weak derivatives.** The [graph](../SpecGeo/Forms.lean#L890-L892) consists of pairs $(u,G)\in L^2(\Omega)\times L^2(\Omega;\mathbb R^d)$ such that, for every constant vector $v$ and every $\phi\in C_c^\infty(\Omega)$,

```math
\int_\Omega(G\cdot v)\phi+\int_\Omega u\,\partial_v\phi=0.
```

```lean
def graph : Submodule ℝ (Jet Ω) where
  carrier := {z | ∀ v : Euc d, ∀ φ : Test Ω, inner ℝ (component Ω v z.snd) (valTest Ω φ) +
      inner ℝ z.fst (valTest Ω (derivative Ω v φ)) = 0}
```

Thus $G=\nabla u$ weakly. The [Dirichlet subspace](../SpecGeo/Forms.lean#L960-L972) is the closure of $(\phi,\nabla\phi)$ in the graph norm $(\Vert u\Vert_2^2+\Vert G\Vert_2^2)^{1/2}$. This is $H^1_0(\Omega)$ even when a pointwise trace would be inconvenient. The maps `valueZero` and `gradZero` return $u$ and $G$.

```lean
def zeroGraph : Submodule ℝ (graph Ω) :=
  (smooth Ω).toLinearMap.range.topologicalClosure
```

```lean
def valueZero : zeroGraph Ω →L[ℝ] EuclideanL2 Ω := (value Ω).comp (zeroGraph Ω).subtypeL
def gradZero : zeroGraph Ω →L[ℝ] EuclideanGradL2 Ω := (gradient Ω).comp (zeroGraph Ω).subtypeL
```

**Why the spectrum is discrete.** For $S$ an [interior Sobolev realization](../SpecGeo/Forms.lean#L981), the two theorems [`poincare`](../SpecGeo/Dirichlet.lean#L54) and [`compact_zero`](../SpecGeo/Dirichlet.lean#L164) prove coercivity of the Dirichlet form and compactness of $H^1_0\hookrightarrow L^2$. In particular, the energy controls the graph norm and a bounded sequence has an $L^2$-convergent subsequence.

```lean
theorem poincare : IsCoercive S.gradH10
theorem compact_zero : IsCompactOperator S.toL2H10
```

The [translation estimate](../SpecGeo/Translation.lean#L66) for a smooth compactly supported zero extension $f$ underlies both arguments. For measurable $U$,

```math
\int_U |f(x+z)-f(x)|^2\,dx\le\|z\|^2\int_{\mathbb R^d}|\nabla f|^2.
```

A large translation separates supports. Small translations control approximation by [finitely many local integrals](../SpecGeo/Translation.lean#L164). The [compact problem](../ShapeAnalysis/Spectrum/ModeCount.lean#L10) uses the canonical realization above.

## 2. From a weak equation to a numbered level

In the [Dirichlet problem](../SpecGeo/Forms.lean#L268-L273) the form is $a(u,v)=\int_\Omega\nabla u\cdot\nabla v$ and $\gamma u$ is the $L^2$ representative. The [solution space and eigenspace](../SpecGeo/Variational.lean#L407-L420) distinguish the graph and its image in $L^2$.

```math
S_\lambda=\{u\in H^1_0:a(u,v)=\lambda\langle\gamma u,\gamma v\rangle\ \forall v\in H^1_0\},
\qquad E_\lambda=\gamma S_\lambda.
```

```lean
def variationalSolutionSpace (P : VariationalEigenproblem V W) (lam : ℝ) : Submodule ℝ V where
  carrier := {u | ∀ v : V, P.a u v = lam * inner ℝ (P.γ u) (P.γ v)}
```

```lean
def variationalEigenspace (P : VariationalEigenproblem V W) (lam : ℝ) : Submodule ℝ W :=
  (variationalSolutionSpace P lam).map P.γ.toLinearMap
```

The zero vector belongs to every solution space. An eigenvalue requires a nonzero solution. The [injectivity of the value map](../SpecGeo/Forms.lean#L981-L987) preserves the dimension.

**Min–max.** The [admissible spaces](../SpecGeo/Variational.lean#L139-L187) carry a basis indexed by `Fin k.val`, and $\gamma$ is nonzero on every nonzero vector in each space. Their Rayleigh suprema form a set whose infimum is

```math
\lambda_k=\inf_{\dim L=k}\sup_{0\ne u\in L}
\frac{a(u,u)}{\|\gamma u\|^2},\qquad k=1,2,\ldots.
```

```lean
abbrev SpectralIndex := ℕ+
```

```lean
noncomputable def variationalEigenvalueAt
    (P : VariationalEigenproblem V W) (k : ValidVariationalIndex P) : ℝ :=
  sInf (variationalMinMaxSet P k.val)
```

[Validity](../SpecGeo/Variational.lean#L195-L208) requires nonempty sets and the appropriate upper and lower bounds for the two extrema. [`SpecGeo.valid`](../ShapeAnalysis/Spectrum/SpecGeo.lean#L11-L19) proves this at **every** positive Dirichlet rank. This prevents an empty infimum from silently defining a level.

```lean
theorem valid (k : SpectralIndex) : IsValidVariationalIndex (problem Ω) k
```

```lean
noncomputable def level (k : SpectralIndex) : ℝ :=
  variationalEigenvalueAt (problem Ω) ⟨k, valid Ω k⟩
```

**Counting multiplicity.** The [spectral band](../SpecGeo/Variational.lean#L521) spans the solution spaces with eigenvalues in a set. The [count functions](../SpecGeo/Variational.lean#L851-L852) take the dimension of this span. The bands bounded above are [finite dimensional](../SpecGeo/Variational.lean#L601-L606).

```lean
def spectralBand (s : Set ℝ) : Submodule ℝ V :=
  ⨆ t : s, variationalSolutionSpace P.toVariationalEigenproblem t.val
```

```lean
def countLE (r : ℝ) : ℕ := Module.finrank ℝ (P.spectralBand (Iic r))
def countLT (r : ℝ) : ℕ := Module.finrank ℝ (P.spectralBand (Iio r))
```

The [rank equivalences](../SpecGeo/Variational.lean#L889-L900) are $\lambda_k\le r\iff k\le N_{\le}(r)$ and $\lambda_k\lt r\iff k\le N_{\lt }(r)$. Consequently $N_{\lt }(b)-N_{\le}(a)$ counts precisely the open interval $(a,b)$ for $a\lt b$.

```lean
theorem level_le_iff (k : ValidVariationalIndex P.toVariationalEigenproblem) (r : ℝ) :
    variationalEigenvalueAt P.toVariationalEigenproblem k ≤ r ↔ k.val.val ≤ P.countLE r
```

```lean
theorem level_lt_iff (k : ValidVariationalIndex P.toVariationalEigenproblem) (r : ℝ) :
    variationalEigenvalueAt P.toVariationalEigenproblem k < r ↔ k.val.val ≤ P.countLT r
```

In particular [simplicity at rank two](../ShapeAnalysis/Applications/TriangleSimplicity/TriangleSimplicity/Spectrum.lean#L10-L18) means $\dim_{\mathbb R}E_{\lambda_2}=1$, equivalently $\lambda_1\lt \lambda_2\lt \lambda_3$.

```lean
theorem simple_iff (T : Triangle) : SimpleSecond T ↔ Gaps T
```

## 3. What a numerical certificate proves

**Finite problem.** [Intval2Lean](../vendor/intval2lean/Intval2Lean/IndexedSpectrum.lean#L54-L56) asks for a nondecreasing list satisfying a polynomial identity for every real $t$. With $B$ positive definite, this fixes the roots with multiplicities. A [box](../vendor/intval2lean/Intval2Lean/Interval.lean#L14) is closed.

```math
\det(A-tB)=\det B\prod_{j=0}^{n-1}(\mu_{j+1}-t),\qquad
s_{\rm lo}\le\mu_{i+1}\le s_{\rm hi}.
```

```lean
def RankedEigenvalue (A B : Reals n n) (k : Fin n) (s : Box) : Prop :=
  ∃ values : Fin n → ℝ, Monotone values ∧
    (∀ t : ℝ, (A - t • B).det = B.det * ∏ i, (values i - t)) ∧ s.Holds (values k)
```

The [index conversion](../ShapeAnalysis/Certificates/Dirichlet.lean#L12) takes `1 : Fin 3` to the second level.

```lean
def ordinal (i : Fin n) : SpectralIndex := ⟨i.val + 1, Nat.succ_pos _⟩
```

**Conforming approximation.** [`Conforming`](../ShapeAnalysis/Numerics/FEM/Ritz.lean#L13) realizes the coefficient vector $x$ as $v_h$ with $\Vert \nabla v_h\Vert_2^2=x^\top Ax$ and $\Vert v_h\Vert_2^2=x^\top Bx$. The [error estimate](../ShapeAnalysis/Numerics/FEM/Projection.lean#L22) quantifies over the entire energy-orthogonal complement.

```lean
structure Conforming (Ω : EuclideanDomain d) (P : Pencil n) where
  embed : (Fin n → ℝ) →ₗ[ℝ] zeroGraph Ω
  stiffness (x) : ‖gradZero Ω (embed x)‖ ^ 2 = x ⬝ᵥ P.A.mulVec x
  mass (x) : ‖valueZero Ω (embed x)‖ ^ 2 = x ⬝ᵥ P.B.mulVec x
```

```lean
def ErrorBound (C : ℝ) : Prop := ∀ w : zeroGraph Ω,
    (∀ y, inner ℝ (gradZero Ω (V.embed y)) (gradZero Ω w) = 0) →
    ‖valueZero Ω w‖ ≤ C * ‖gradZero Ω w‖
```

The [pentagon proof](../ShapeAnalysis/Applications/Pentagon/Projection.lean#L37) supplies $C=1/\sqrt{2.9}$. For [triangles](../ShapeAnalysis/Certificates/TriangleProjection.lean#L19), the constant follows from geometry at depth $d$. Neither application asks the caller to prove the estimate.

```lean
theorem projection_error (d : ℕ) :
    (F.p1 (enumerate d)).ErrorBound (F.projectionConstant d)
```

Two facts discharge the pentagon estimate. [Domain monotonicity](../ShapeAnalysis/Spectrum/Comparison.lean#L53) says that $\Omega\subseteq D$ implies $\lambda_k(D)\le\lambda_k(\Omega)$. The [sharp Poincaré inequality](../ShapeAnalysis/Analysis/Poisson.lean#L24) then controls every $u\in H^1_0(\Omega)$ by its gradient.

```lean
theorem level_antitone (hs : (Ω.carrier : Set (Euc d)) ⊆ D.carrier) (k : SpectralIndex) :
    level D k ≤ level Ω k
```

```lean
theorem sharp_poincare (u : zeroGraph Ω) :
    level Ω 1 * ‖valueZero Ω u‖^2 ≤ ‖gradZero Ω u‖^2
```

The [projection theorem](../ShapeAnalysis/Numerics/FEM/Ritz.lean#L96) uses these estimates through the projection `R`. If the shifted negative indices place the Ritz value in $[\ell,r]$ with $\ell\ge0$, its conclusion is $\ell/(1+C^2\ell)\le\lambda_{i+1}\le r$.

```lean
theorem Projection.enclosure {V : Conforming Ω P} {C : ℝ} (R : V.Projection C) (i : Fin n)
    (s : Box) (hl : 0 ≤ (s.lo : ℝ))
    (hlo : Indexed.negIndex (P.A - (s.lo : ℝ) • P.B) ≤ i.val)
    (hup : Indexed.negIndex ((s.hi : ℝ) • P.B - P.A) ≤ n - 1 - i.val) :
    SpecGeo.level Ω (ordinal i) ∈ Set.Icc ((s.lo : ℝ) / (1 + (s.lo : ℝ) * C ^ 2)) (s.hi : ℝ)
```

**Continuous enclosures.** The [flux count](../ShapeAnalysis/Certificates/FluxInertia.lean#L62) uses `D` for the weak gradient, `M` for the value map and `P` for the compact problem. The flux condition is $-\operatorname{div}\sigma_i=x_i$ in the weak sense. The factorization `C` represents the [flux matrix](enclosures.md) divided by $r\gt0$. Its negative pivot count gives $N_{\le}(a)+n_-(Q)\le N_{\lt}(b)$.

```lean
theorem flux_count (x : Fin n → zeroGraph Ω) (s : Fin n → EuclideanGradL2 Ω)
    (h : ∀ i y, inner ℝ (s i) (D y) = inner ℝ (M (x i)) (M y))
    {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 0 < r) (C : LDL n)
    (he : ∀ i j, inner ℝ (D (x i)) (D (x j)) - (a+b)*inner ℝ (M (x i)) (M (x j)) +
      a*b*inner ℝ (s i) (s j) = r * (C.entry i j : ℝ)) :
    (P).countLE a + C.count ≤ (P).countLT b
```

[`ranked_of_counts`](../ShapeAnalysis/Certificates/ResidualIndex.lean#L73) combines two counts. If $\lambda_p\le a$ for $p\gt0$ and $b\le\lambda_{m+1}$, then $r$ levels in $(\ell,b)$ and $t$ levels in $(a,u)$ imply

```math
N_{\le}(\ell)\le m-r<k\le p+t\le N_{<}(u).
```

Here $r,t$ are lower bounds on counts. When $p=0$, the lower exterior hypothesis is vacuous.

```lean
theorem ranked_of_counts (k : SpectralIndex) {p m r t : ℕ} {a b l u : ℝ}
    (hp : ∀ h : 0 < p, level Ω ⟨p,h⟩ ≤ a)
    (hm : b ≤ level Ω ⟨m+1,by omega⟩)
    (hl : (compactProblem Ω).countLE l + r ≤ (compactProblem Ω).countLT b)
    (hu : (compactProblem Ω).countLE a + t ≤ (compactProblem Ω).countLT u)
    (hr : m < k.val + r) (ht : k.val ≤ p + t) :
    level Ω k ∈ Set.Ioo l u
```

In the [pentagon application](../ShapeAnalysis/Applications/Pentagon.lean), $p=0$, $m=2$ and $b=7.3$. The function `eigenvalue` is [`SpecGeo.level Ω`](../ShapeAnalysis/Applications/Pentagon/Domain.lean#L60). The conclusion `Set.Ioo` gives strict inequalities.

```lean
theorem laplacian_bounds :
    eigenvalue 1 ∈ Set.Ioo 2.963671 2.963788 ∧
    eigenvalue 2 ∈ Set.Ioo 6.621099 6.625305
```

## 4. Hypotheses in the other applications

**Variation.** An [isolating interval](../ShapeAnalysis/Spectrum/Isolation.lean#L12-L22) contains just rank $k$ and excludes both endpoints at that rank. The upper endpoint lies strictly below rank $k+1$. A unit mode solves the weak equation with $\Vert \gamma u\Vert=1$.

```lean
structure IsolatedLevel (Ω : EuclideanDomain d) (k : SpectralIndex) (a b : ℝ) : Prop where
  left : a < level Ω k
  right : level Ω k < b
  before : (compactProblem Ω).countLE a + 1 = k.val
  through : (compactProblem Ω).countLE b = k.val
```

```lean
structure UnitMode (Ω : EuclideanDomain d) (k : SpectralIndex) (u : zeroGraph Ω) : Prop where
  unit : ‖valueZero Ω u‖ = 1
  equation (v : zeroGraph Ω) :
    inner ℝ (gradZero Ω u) (gradZero Ω v) = level Ω k * inner ℝ (valueZero Ω u) (valueZero Ω v)
```

**Optimization.** [Fixed area](../ShapeAnalysis/Optimization/FixedArea.lean) is $s_0s_1=1$, or $|T_s|=9/2$. [`IsMinOn first fixed s`](../ShapeAnalysis/Optimization/RightMinimum.lean#L83) expresses $\forall t\in F,\ J(s)\le J(t)$. Feasibility $s\in F$ appears separately.

```lean
theorem fixed_iff (s : Scales) : s ∈ fixed ↔ Triangle.area (shape s) = 9/2
```

[`MinimizesUpTo`](../ShapeAnalysis/Optimization/Problem.lean#L8) also requires $J(x)=J(a)\iff x\sim a$ on $S$. The rectangle proof establishes this stronger equality case.

```lean
structure MinimizesUpTo [Preorder Y] (S : Set X) (R : Setoid X) (J : X → Y) (a : X) : Prop where
  feasible : a ∈ S
  minimal : IsMinOn J S a
  equality : ∀ ⦃x⦄, x ∈ S → (J x = J a ↔ R.r x a)
```

**Inverse problems.** [Invariance](../ShapeAnalysis/Geometry/Symmetry.lean#L9) is the forward implication $x\sim y\Rightarrow F(x)=F(y)$ for $x,y\in S$. [Identification](../ShapeAnalysis/Inverse/Identification.lean#L8-L18) is its converse. Classification gives the equivalence. For rectangles $R$ permits exchange of the sides.

```lean
def InvariantOn (S : Set X) (R : Setoid X) (F : X → Y) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → R.r x y → F x = F y
```

```lean
def IdentifiesOn (S : Set X) (R : Setoid X) (F : X → Y) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → F x = F y → R.r x y
```

```lean
def ClassifiesOn (S : Set X) (R : Setoid X) (F : X → Y) : Prop :=
  InvariantOn S R F ∧ IdentifiesOn S R F
```

## 5. Replaying the checks

From the repository root, run

```sh
lake exe cache get
lake build ShapeAnalysisAll TriangleSimplicity
lake env lean -j1 -DautoImplicit=false Tests/Semantics.lean
lake env lean -j1 -DautoImplicit=false Tests/Variation.lean
```

[`Tests/Semantics.lean`](../Tests/Semantics.lean) prints the declarations with their arguments and checks axiom dependencies. Use `#print` to unfold a definition and `#check` to inspect all hypotheses of a theorem, including variables introduced at namespace scope. A successful axiom check tests which axioms the proof uses. Checking the intended mathematical interpretation still requires comparing the definitions and quantifiers above.
