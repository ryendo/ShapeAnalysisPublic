# Recovering a rectangle from two measurements

**Abstract.** For rectangles with positive side lengths, area and perimeter form a complete invariant up to exchange of the sides. The same parameter space gives a sharp perimeter inequality with its full equality case.

## 1. Shapes and observations

Write $S=(0,\infty)^2$. The parameter $p=(a,b)\in S$ records the side lengths, so a choice of centre or orientation plays no role. The remaining equivalence and the observation map are

```math
(a,b)\sim(c,d)\iff (a,b)=(c,d)\ \text{or}\ (a,b)=(d,c),
\qquad F(a,b)=(ab,2(a+b)).
```

In [`Rectangles.lean`](../ShapeAnalysis/Applications/Rectangles.lean) these are `unordered` and `data`. The admissible set `positive` is explicit because `Sides` itself is all of $\mathbb R^2$.

## 2. Classification

**Theorem 1.** For all $p,q\in S$, $F(p)=F(q)$ if and only if $p\sim q$.

```lean
theorem recover : ClassifiesOn positive unordered data
```

**Proof.** Exchanging two sides preserves their sum and product. Conversely, assume $a+b=c+d$ and $ab=cd$. Substituting these identities gives

```math
(a-c)(a-d)=a^2-(c+d)a+cd=a^2-(a+b)a+ab=0.
```

Thus $a=c$ or $a=d$, and the sum determines the other side. These two implications are precisely the fields of [`ClassifiesOn`](../ShapeAnalysis/Inverse/Identification.lean). $\square$

For interpretation, given compatible data $(A,P)$ the sides are the two roots of $t^2-(P/2)t+A=0$. Hence

```math
\{a,b\}=\left\{\frac{P+\sqrt{P^2-16A}}4,\frac{P-\sqrt{P^2-16A}}4\right\}.
```

This formula illustrates the result. The formal proof establishes uniqueness by factorization and needs no choice of square root.

## 3. The double root and the square

**Theorem 2.** If $ab=1$ and $a,b\gt 0$, then $P\ge4$ with equality exactly at $(1,1)$.

```lean
theorem square : MinimizesUpTo unitArea unordered perimeter (1,1)
```

**Proof.** Multiply $a+b-2$ by $a$. Since $ab=1$, the result is $(a-1)^2$. Positivity of $a$ gives the inequality, and equality forces $a=b=1$. The square is feasible, so [`MinimizesUpTo`](../ShapeAnalysis/Optimization/Problem.lean) records both the minimum and its equality case. Equivalently, this is the point where the two roots above coincide. $\square$

See [the semantic guide](semantics.md) for the quantifiers in these two predicates. Both proofs and their axiom checks run with `lake env lean -j1 -DautoImplicit=false ShapeAnalysis/Applications/Rectangles.lean` after `lake build`.
