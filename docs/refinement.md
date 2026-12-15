# Refinement and equilibrated fluxes

Consider the homogeneous Dirichlet problem. The numerical examples use the open triangle $T$ with vertices $(2,-1),(-1,2),(-1,-1)$. The trial space and the load space are independent. Refining one affects only part of the proof.

## A certificate for the lower bound

Let $V$ be a finite-dimensional conforming trial space. Write $f_z$ for the piecewise constant load with coefficient vector $z$. An equilibrated flux $\sigma_z$ must satisfy

```math
(\sigma_z,\nabla w)=(f_z,w)\qquad(w\in H^1_0(T)).
```

[Conforming.solve](../ShapeAnalysis/Numerics/FEM/Projection.lean) projects $\sigma_z$ orthogonally onto $\nabla V$ to obtain the discrete Poisson solution $v_z$. Define the load and defect Gram matrices by

```math
z^\top Mz=\|f_z\|_2^2,\qquad z^\top Gz=\|\sigma_z-\nabla v_z\|_2^2.
```

Assume $KM-G\succeq0$ and $\inf_z\Vert w-f_z\Vert_2^2\le H\Vert\nabla w\Vert_2^2$ for all $w\in H^1_0(T)$. For a residual orthogonal to $V$ in energy, take the $L^2$ projection $f_z$ of $w$ onto the loads. Then

```math
\|f_z\|_2^2=(\sigma_z-\nabla v_z,\nabla w)
\le\sqrt K\,\|f_z\|_2\|\nabla w\|_2.
```

Orthogonality yields the squared projection constant $H+K$. With $H,K\ge0$ and the endpoint counts for $0\le l\le\mu_k\le u$, [Hypercircle](../ShapeAnalysis/Certificates/Hypercircle.lean) gives

```math
\frac{l}{1+l(H+K)}\le\lambda_k(T)\le u.
```

## Exact three-load example

For the [centroid hat](centroid-fem.md) $h$, let $p_i$ denote the three branch gradients. Given independent values $z_i$ on the three elements, put

```math
a=\tfrac13\sum_i z_i,\qquad b=\tfrac13\sum_i z_i p_i,
\qquad f_z=a+Dh[b],\qquad
\sigma_z(x)=-\tfrac a2 x-(h(x)-\tfrac13)b.
```

[FanFlux](../ShapeAnalysis/Numerics/FEM/FanFlux.lean) proves $f_z=z_i$ on each element and the balance identity. For $V=\operatorname{span}\lbrace h\rbrace$ take $v_z=ah/4$. [FanMoments](../ShapeAnalysis/Numerics/FEM/FanMoments.lean) and [FanGram](../ShapeAnalysis/Numerics/FEM/FanGram.lean) yield

```math
M=\tfrac32 I_3,\qquad
G=\tfrac16 M-rr^\top,\qquad r=\tfrac16(1,1,-2)^\top.
```

Thus $K=1/6$ works, and $z=(1,-1,0)$ gives equality since $r^\top z=0$. This proves optimality for this particular reconstruction. With the common diameter bound $\sqrt{18}$, [FanCertificate](../ShapeAnalysis/Certificates/FanCertificate.lean) takes $H=18$ and $l=u=8$, giving $24/439\le\lambda_1(T)\le8$. The large load approximation cost explains the weak lower bound.

## Cell averages and subdivision

For a convex planar cell $E$ of diameter at most $D$, apply the [segment estimate](../ShapeAnalysis/Analysis/CellEstimate.lean) from $x$ to the midpoint $m$ of $x,y$.

```math
|w(m)-w(x)|^2\le\frac{D^2}{2}\int_0^{1/2}|\nabla w((1-t)x+ty)|^2\,dt.
```

Integration in $x$ introduces $(1-t)^{-2}$. Exchange $x,y$ to cover the other half. The [mean estimate](../ShapeAnalysis/Analysis/CellAverage.lean) gives $\int_E|w-\overline w_E|^2\le D^2\int_E|\nabla w|^2$. [MeshData](../ShapeAnalysis/Numerics/FEM/MeshData.lean) passes to the zero-trace graph. [CellLoads](../ShapeAnalysis/Numerics/FEM/CellLoads.lean) realizes the indicators and the positive diagonal load matrix.

[Quarters](../ShapeAnalysis/Numerics/FEM/Quarters.lean) uses weights $2w_j-\delta_{ij}$ on corner $i$ and $1-2w_j$ in the central triangle. After $d$ refinements there are $4^d$ triangles and lengths shrink by $2^{-d}$. For the reference triangle [Refinement](../ShapeAnalysis/Numerics/FEM/Refinement.lean) yields $H_d=18/4^d$, including $H_4=9/128$. [CellSpectrum](../ShapeAnalysis/Numerics/FEM/CellSpectrum.lean) proves $\lambda_k(T)\ge4^d/18$ if $k\gt4^d$. At depth five this gives $\lambda_{1025}\ge512/9$.

## Line integrals and correction

Suppose $L\ge0$ and $x-Le\notin T$ for every $x\in T$. For a cell $E$, [Sweep](../ShapeAnalysis/Numerics/FEM/Sweep.lean) defines

```math
\sigma_E(x)=e\int_0^L\mathbf1_{E\cap T}(x+te)\,dt.
```

Changing variables to $y=x+te$ reduces the balance identity for a compactly supported test to $\varphi(y)-\varphi(y-Le)=\varphi(y)$. Closure gives the identity for every zero-trace test. [SweepBound](../ShapeAnalysis/Numerics/FEM/SweepBound.lean) extends the load by zero, applies Cauchy–Schwarz along the segment and integrates the translated squared load over the plane. It proves $\Vert\sigma_z\Vert_2^2\le(L\Vert e\Vert)^2\Vert f_z\Vert_2^2$.

The difference of two equilibrated maps is orthogonal to gradients. [FluxCorrection](../ShapeAnalysis/Certificates/FluxCorrection.lean) subtracts the projection of the defect onto the range of this difference, minimizing the corrected norm for that range. Both projections decrease the norm. [SweepCertificate](../ShapeAnalysis/Certificates/SweepCertificate.lean) therefore proves $KM-G\succeq0$ for $K=(L\Vert e\Vert)^2$ before and after correction. A horizontal sweep of length three gives $K=9$ on the reference triangle. [P1 elements](p1.md) also admit altitude sweeps.

## What refinement can improve

When the trial space grows with the mesh, [P1 convergence](p1-convergence.md) gives a vanishing projection constant. The squared projection constant is at most $3D^4\sum_i\Vert\nabla w_i\Vert^2/4^d$ on a full grid of depth $d$, where $D$ bounds the edge lengths and $w_i$ are the barycentric coordinates of the original triangle. The explicit sweep constant is unchanged.

[Conforming.error_floor](../ShapeAnalysis/Certificates/ProjectionLimit.lean) proves that any squared projection constant for a fixed $n$-dimensional trial space is at least $1/\lambda_{n+1}$. For the [quartic space](quartic-fem.md), $\lambda_4=17\pi^2/9$, so a valid corrected certificate requires

```math
K\ge\frac9{17\pi^2}-\frac{18}{4^d}.
```

[Tests/Spectrum.lean](../Tests/Spectrum.lean) checks $K\gt7/200$ for $d\ge5$. The [second-level comparison](../Tests/Refinement.lean) reads

```math
\frac{1}{3/40+18/4^d+K}\le\lambda_2(T)\le40/3.
```

To separate this lower bound from $\lambda_1=5\pi^2/9$ requires $K\lt9/(5\pi^2)-3/40-18/4^d$. The uniform certificate does not meet that threshold. Transferring $1/6$ from the centroid calculation would also require a new proof for the changed loads and trial space. See the [exact spectrum](sine-spectrum.md) for independent values of the second and third levels.

## Reproduction

Run the [integration checks](integration.md) for the following declarations and the [P1 tests](../Tests/P1.lean).

```lean
import ShapeAnalysis.Certificates.FanCertificate
import ShapeAnalysis.Numerics.FEM.CellSpectrum
import ShapeAnalysis.Certificates.SweepCertificate
open ShapeAnalysis.FEM
#check Reference.Fan.enclosure
#check Reference.refined_data
#check Reference.spectral_tail
#check Sweep.flux_balance
#check Sweep.flux_bound
#check Reference.corrected_psd
#check Reference.corrected_enclosure
```
