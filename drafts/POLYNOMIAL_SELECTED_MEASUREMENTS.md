# Small Measurements in a Selected Vacuum

This note uses the cell estimate and the empty-annulus case of the long comparison in [F, YM4_Factoriality.tex](YM4_Factoriality/YM4_Factoriality.tex#L831). It concerns the actual probability behind the [measurement criterion](POLYNOMIAL_FACTORIALITY.md), including observations with arbitrarily many outcomes. First the microscopic cutoff is removed at each fixed scale, in the ordered limits of F. All the estimates below are uniform in the chosen ergodic state in the sense of those limits.

## 1. Comparison on a shrinking box

Use a fixed large compatible cell of side $b$ and the ordinary Wilson probability $P$ of period $2b$ with the same cutoff as the preparation $\mu$ of [F, lines 130–156](YM4_Factoriality/YM4_Factoriality.tex#L130). Place a spacetime box of radius $r$ in the central part of the cell. Write $I$ for all its microscopic links. Let $E$ denote the links outside the concentric box of radius $s$, where
$$
 d=s/r\ge c(1+|\log r|)^\sigma,\qquad s\le r^\lambda
$$
with fixed small positive $\sigma,\lambda$ as in F. Use fixed slack in the radii to accommodate rounding and a microscopic wall. The following joint-law estimate holds for $3/2<\kappa<2$,
$$
 \limsup_{\rm ord}
 \left\|\mu_{I,E}-P_I\otimes\mu_E\right\|_{\rm TV}
 \le C_{b,\kappa} d^{-\kappa/16}.                              \tag{1}
$$
Here the two terms on the left are compared before passing to limits. In particular the marginal estimate holds in total variation on the full microscopic alphabet, however fine it is. The power $1/16$ is harmless in this application.

**Proof.** In the ordinary comparison cube, the empty-annulus estimate [F, equation with label `eq:longface`](YM4_Factoriality/YM4_Factoriality.tex#L837) implies
$$
       \|P_{I,E}-P_I\otimes P_E\|_{\rm TV}
                   \le C d^{-\kappa}+C_m d^{-m}
$$
for every fixed $m$. This follows by integrating the tolerated part of the density and adding the excess. Use this estimate on the comparison cube only, where the original Wilson probability is used. The range of [F's count lemma](YM4_Factoriality/YM4_Factoriality.tex#L495) holds for the arm from $r$ to $s$ by taking its lower fractional index below $\lambda$, with a sufficiently late microscopic cutoff.

First take an arbitrary real test $h$ of modulus at most one involving only exterior data inside a larger box strictly inside the cell, in addition to $I$. Set
$$
 B=h(I,E)-\int h(u,E)\,P_I(du).
$$
Apply F's cell bound to $B$. In the comparison cube the fifteen other reflected factors in the sixteenth power of its reflected root are a function of the exterior, of modulus at most $2^{15}$. Under the product measure the integral vanishes because the test has been centred for **each** exterior input. Thus the absolute integral in the comparison cube is at most $2^{16}(C d^{-\kappa}+C_m d^{-m})$. Take the root and use the bounded cost for the fixed large cell. All constants come before the supremum over tests.

For general exterior tests integrate out the links beyond the larger box given its wall. The preparation lies outside that box eventually in the ordered limits. The plaquette action with the wall held fixed makes this integration independent of the central links. It produces another test of the first kind and commutes with integration against $P_I$. This is the same wall argument as [F, lines 2139–2143](YM4_Factoriality/YM4_Factoriality.tex#L2139). It proves (1). Independent private seeds and common local probability kernels on $I$ are permitted by contraction. $\square$

For $r=a_j j^A$ with fixed $A$ and $s=r^{1/2}$ the error is $O(e^{-c j})$. A function of the box bounded by any fixed power of $j$ therefore has the same expectation up to an exponentially small error in these two probabilities. Finite products may be treated as one test when all supports fit inside the box. For an unbounded test $Z$ with $p$th moments bounded by $Cj^B$ in both laws for some $p>1$, clipping at $e^{c j/(2p)}$ gives the same conclusion with a smaller positive exponent. Moment control in just one law would be insufficient for this last statement.

## 2. A bound on a whole outcome partition in the physical space

There is a stronger bound for two arms, using [F, lines 825–839](YM4_Factoriality/YM4_Factoriality.tex#L825) **directly in the prepared law**. Let $E_1,\ldots,E_m$ be the mutually orthogonal time-zero outcome projections of one local row measurement, with sum one. More generally take any finite joint partition of row measurements all made from microscopic links inside a ball of radius $r$. Use continuity partitions as in F so the limiting multipliers are the row indicators. Put $p_i=\langle\Omega,E_i\Omega\rangle$. For $t$ with $d=t/(4r)$ in the same range, leaving slack in the upper endpoint, we have for every set of outcomes $J$
$$
 \sum_{i\in J}\|T_t(E_i-p_i)\Omega\|^2
 \le C d^{-2\kappa}\sum_{i\in J}p_i^2(1-p_i)^2+C_{m'} d^{-m'}
 \quad(m'>0).                                                     \tag{2}
$$
The last constant depends on the requested power $m'$ and is **independent of the number of outcomes**.

Indeed use the full pair of outcome variables at time zero and time $2t$. The two arms of length $t/4$ are disjoint. Their joint probability differs from the product of the marginals by a signed measure of density bounded by $C d^{-2\kappa}$ relative to that product and a remainder of total variation $C_{m'}d^{-m'}$. This is exactly the two-arm excess bound, followed by the observation maps. The two marginals agree in the limit by translation invariance. Pass to the finite alphabet at fixed $r,t$. For the individual centred indicator $f_i=1_i-p_i$ its covariance is $\|T_t f_i\|^2$ by [the row heat identity](YM4_Factoriality/YM4_Factoriality.tex#L1434). For the tolerated density sum the squares of the first norms $2p_i(1-p_i)$. For the remainder use
$$
             \left|\sum_{i\in J} f_i(x) f_i(y)\right|\le 2 ,
$$
by Cauchy–Schwarz since $\sum_i f_i(x)^2\le2$. This proves (2) without a union bound.

Writing $Q=1-e_N$ for the part orthogonal to the global polynomial sector and $P_\Lambda=\mathbf1_{[0,\Lambda]}(H)$, it follows that
$$
 \sum_{i\in J}\|P_\Lambda Q E_i\Omega\|^2
 \le e^{2t\Lambda}\Big(Cd^{-2\kappa}\sum_{i\in J}p_i^2(1-p_i)^2
                          +C_{m'}d^{-m'}\Big).                      \tag{3}
$$
Indeed $Q$ commutes with the energy projections and kills the vacuum. The same estimate holds for the entire centred vectors with $Q$ omitted and $E_i$ replaced by $E_i-p_i$.

In a fixed bounded spatial region take $O(r^{-3})$ such partitions, with arbitrary overlaps and no restriction on the number of outcomes per partition. Put $t=r^\theta$ with $0<\theta<1-3/(2\kappa)$ and choose $\lambda<\theta$. For $\Lambda\le c r^{-\theta}$ the sum of (3) over all these partitions tends to zero at least as fast as
$$
                       C r^{2\kappa(1-\theta)-3}.
$$
Thus every $\theta<1/4$ with $\theta>0$ is available. Any fixed power of $|\log r|$ in the count of partitions is harmless after a small loss in the exponent. This includes separate observations of the construction made at a polynomial number of offsets per spatial mesh cell. It is a spatial count. Summing over a fourth mesh direction by the same argument would fail.

## 3. Why this does not prove equality

Estimate (3) holds already with the vacuum alone in place of the polynomial sector. It controls a whole shrinking partition at once, even all bounded functions on it by the same two-arm argument. It does not control multiplication by the outcomes on a vector built up from earlier measurements. In particular the join of algebras of the small balls is not the linear span of the individual outcome projections. A joint table of measurements spread across a region of fixed diameter no longer fits in a shrinking box. Finally, the inverse heat factor in (3) prevents removal of the energy cutoff at fixed resolution.

For the application which uses the polynomial fields themselves see [the two-square measurements](POLYNOMIAL_TWO_SQUARE_MEASUREMENTS.md).
