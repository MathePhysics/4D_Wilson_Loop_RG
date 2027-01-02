# A Wilson correlation inequality that separates the compact Abelian theory

28 December 2026 · Main proposal

**Conjecture (G)** is for four-dimensional periodic pure $SU(2)$ Wilson theory at fixed renormalised coupling. Its statement makes sense unchanged for compact $U(1)$. There is no adjoint Casimir or beta-function coefficient in the inequality. The proposed distinction comes from the correlations themselves.

With the fixed-volume inputs of the project, (G) gives $r_0(t)\ge0.81$ at one physical size. For compact $U(1)$, (G) fails on the same sequence of lattice geometries and bare couplings by the [electric-flux estimate](U1_WILSON_FLUX.md). I have no proof of (G) for $SU(2)$.

## The two measurements

Use spatial size $N^3$ in lattice units. Write $\mu_l$ for the Wilson law at time period $l$ and inverse bare coupling $b$. Take $n$ even, $n\simeq N/4$, and $m=N$. All expectations in a comparison have the same $N,b$.

1. At times $0,n/2$ on the short torus take two arbitrary finite partitions of the respective spatial link configurations by gauge-invariant events $A_i,D_k$. Write $p_{ik}=\mu_n(A_i\cap D_k)$, $a_i=\mu_n(A_i)$ and $c_k=\mu_n(D_k)$. The overlap of the joint and independent probability tables is
$$
 {\cal O}=\sum_{i,k}\min(p_{ik},a_ic_k)
     =1-\tfrac12\sum_{i,k}
          |\operatorname{Cov}_{n}(\mathbf1_{A_i},\mathbf1_{D_k})|.
$$
2. On the two tori measure the mean normalised real plaquette trace $\bar s$, averaged over all sites and all six planes. Equivalently measure the connected variance of the local Wilson force. With $S=\sum_p(1-s_p)$, Lie derivatives $D_e^a$ in orthonormal directions of the link $e$, and the positive defining-representation Casimir $C_F$, set
$$
 {\cal F}_l=\frac{b}{4 C_F lN^3}
        \sum_{e,a}\operatorname{Var}_l(D_e^a S)
      =6\langle\bar s\rangle_l .
$$
The equality follows by two Haar integrations by parts, as in [the calculation of (14)](COLOUR_FACE_CORRELATION.md#L131). It also holds for $U(1)$ with $D_e=\partial_{A_e}$ and $C_F=1$. Only the plaquettes incident to $e$ enter each force. The sum of squares is gauge invariant.

## The inequality

Use the project tuning $a_K=uL^{-K}$, $\beta_K=g_0(K,\bar g)^{-2}$, and physical sizes $R_j=2uL^j$, $j\ge0$. Put $N=2L^{K+j}$ and take the largest even $n\le N/4$. Let $b_->0$ be the lower linear coefficient in the [coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L962). Take indices $K$ with $\beta_K-\beta_{K-1}\ge b_-/2$. There are infinitely many by telescoping the lower bound $\beta_K\ge b_-K-O(1)$.

I propose that for every fixed $j$, on $\beta_{K-1}\le b\le\beta_K$ and for every pair of the partitions above,
$$
 \boxed{\displaystyle
  \left(\log\frac1{\mathcal O}\right)^2
  \le C(1+j)\,2nN^3\,({\cal F}_n-{\cal F}_m)
        +\epsilon_{K,j}(b).
 }\tag{G}
$$
Here $C$ may depend on the fixed reference coupling and the blocking factor. It must be finite and independent of $K,j$ and of the measurements. The error is nonnegative and independent of the partitions. Zero error works, and it suffices that $\int_{\beta_{K-1}}^{\beta_K}\epsilon_{K,j}(b)\,db\to0$ at each fixed $j$. A uniformly vanishing error on the whole interval also suffices, by the separate argument below.

The right side before the error is $12 C(1+j)nN^3(\langle\bar s\rangle_n-\langle\bar s\rangle_m)$. It asks for a **signed** response of a local variance to changing the time period. The left side is quadratic in the total connected correlation near independence. When the two tables become almost disjoint, the logarithm makes the test more stringent. This is what lets it rule out compact electrodynamics even though its local force has nonzero variance. A stronger version with no logarithm on the left is
$$
 \frac{(1-{\cal O})^2}{{\cal O}}\le
      C(1+j)\,2nN^3\,({\cal F}_n-{\cal F}_m)+\epsilon_{K,j}(b),
$$
since $(1-x)/\sqrt{x}\ge\log(1/x)$ for $0<x\le1$. The weaker (G) is sufficient.

## Why this works

### An overlap bound

Write $d$ for the total variation distance of the opposite-slice distribution from the product of its marginals. The infimum of $\mathcal O$ over finite partitions is $1-d$. At finite cutoff the two densities are strictly positive. Gauge-invariant partitions suffice because the kernel is invariant under independent gauge transformations at its ends. The passage to finite partitions follows by approximating the sign of the density difference by rectangles in the product sigma algebra.

Let $T$ be the physical transfer, $Z_l=\operatorname{Tr}T^l$, $p_i$ its normalised thermal weights at time $n$, $r=Z_{2n}/Z_n^2=\sum p_i^2$ and $D=-\log r$. The positive square root of the joint density $p(x,y)$ **pointwise** is the kernel of $T^{n/2}/\sqrt{Z_n}$. With marginals $p_1,p_2$ we have
$$
  1-d \le\int\sqrt{p(x,y)p_1(x)p_2(y)}\,dx\,dy
       \le\sqrt{\max_i p_i}\le r^{1/4}.
$$
The middle inequality is the operator norm bound between the two unit vectors $\sqrt{p_1},\sqrt{p_2}$. Conversely the exchange of two copies gives $d^2\le1-r^2$ by [(9)](COLOUR_FACE_CORRELATION.md#L64). Thus
$$
  \frac D4\le -\log(1-d)\le
         2D+\log(1+\sqrt{1-e^{-2D}}).                             \tag{1}
$$
In particular the left side of (G) cannot diverge at a fixed tuned physical volume with a finite heat trace. This controls the supremum over all resolutions of the measurements.

### The scalar estimate forced by (G)

For $\alpha=m/n\ge2$ set
$$
 H=2\log Z_n-\frac2\alpha\log Z_m
    =-\frac2\alpha\log\sum_i p_i^\alpha.
$$
By Jensen's inequality with probabilities $p_i$ and the decreasing sequence norms, $r^{\alpha-1}\le\sum_i p_i^\alpha\le r^{\alpha/2}$. Therefore
$$
 D\le H\le 2(1-1/\alpha)D\le 2D,\qquad
 \partial_b H=2nN^3({\cal F}_n-{\cal F}_m).                       \tag{2}
$$
The derivative is exact since the Wilson weight is $e^{-bS}$. The bulk constants cancel. Taking the supremum in (G) and using (1) gives
$$
             \frac{H^2}{64}
             \le C(1+j)\,\partial_b H+\epsilon_{K,j}(b).          \tag{3}
$$
This is an important limitation of the proposal. It entails quantitative growth of an inverse purity with bare coupling at fixed geometry. The sign alone is insufficient.

### Integration and cutoff removal

Write $H_-=H(\beta_{K-1})$, $H_+=H(\beta_K)$. Suppose along a subsequence $H_-\ge\delta>0$. If the error tends to zero in integral, (3) gives $H(b)\ge\delta/2$ throughout the interval for large $K$, since the total possible downward variation is bounded by the integral of the error divided by $C(1+j)$. If the error tends uniformly to zero, (3) gives a positive derivative at every $H\ge\delta/2$ for large $K$, with the same conclusion. Divide by $H^2$ and integrate. In either case,
$$
 \liminf_K \left(\frac1{H_-}-\frac1{H_+}\right)
       \ge \frac{b_-}{128 C(1+j)}.                              \tag{4}
$$
For the uniform-error case bound $\epsilon_{K,j}/H^2$ by $4\sup\epsilon_{K,j}/\delta^2$ **inside** the integrand before using the lower bound on the length of the interval.

The same spatial lattice gives $Na_K=R_j$ and $Na_{K-1}=R_{j+1}$. Use the [fixed-volume spectrum](FINITE_VOLUME_MASS_GAP.tex#L57) and [trace bound at shorter times](FINITE_VOLUME_MASS_GAP.tex#L85) only at the two endpoints. Then $H_+$ and $H_-$ converge to $H_j$ and $H_{j+1}$, respectively, with continuum times $R_j/4,R_j$ and $R_{j+1}/4,R_{j+1}$. An additive vacuum energy cancels in (2). If any $H_j=0$ the desired estimate already holds. Otherwise (4) yields
$$
       \frac1{H_J}\ge\frac1{H_0}+
           \frac{b_-}{128C}\sum_{j=0}^{J-1}\frac1{1+j}.
$$
At a finite $J$ we have $H_J\le-\log(0.81)$, hence $r_0(R_J/4)\ge0.81$ by (2). This derivation never differentiates a continuum limit and requires no uniform rate of cutoff removal as $j$ increases.

## Why the identical inequality fails for compact $U(1)$

Keep precisely the same $N,n,m$ and the numerical bare intervals above. At each fixed $j$ both endpoints satisfy $b\ge c_0\log N$ eventually. In the [compact Wilson flux argument](U1_WILSON_FLUX.md#L5) the largest electric-flux probability tends to zero and hence $r\to0$. Consequently $H_-,H_+\to\infty$. The left side of (4) tends to zero, a contradiction for just **one** fixed $j$. This conclusion uses no assumption about the sign of the Abelian plaquette difference. The argument also shows why merely multiplying a bound by the adjoint Casimir would miss a useful distinction.

## Tests that restrict the claim

* **One pair of bounded observables cannot replace the partitions.** A product of many weakly correlated signs can have vanishing maximal correlation but purity strictly below $0.81$. See [the positive transfer example](COLOUR_FACE_CORRELATION.md#L207).
* **Unrestricted bare couplings at a fixed cutoff would be too strong.** With no error, (3) forces $H$ to blow up within a finite bare increment at fixed geometry if it starts positive and remains subject to that bound. The Wilson integral is finite for all finite $b$. This rules out imposing (G) from any bare value all the way to infinity on the same lattice. The tuned interval is essential.
* **The information cost is a substantive assumption.** Near independence (1) only bounds the squared logarithm from above by $O(D)$, whereas (3) uses $D^2$. The proposed comparison is stronger than the scalar inequality used in its deduction. Its proof would have to relate two observables of the Wilson measure.
* **Published supercomputer data test only the local side.** The [matched Wilson plaquette comparison](COLOUR_FACE_CORRELATION.md#L217) uses $SU(3)$ data. The sign at the smallest quoted couplings is unresolved within the errors. The high-statistics $SU(2)$ subtractions there change the spatial volume. None of these data supplies the bound in (G).
