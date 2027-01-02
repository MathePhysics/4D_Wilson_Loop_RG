# Comparing correlations across a torus with the loss of a local Wilson correlation

28 December 2026

**The conjecture is (W) in §1.** All its observables are measured in one ordinary periodic Wilson ensemble. It would imply a thermal purity of at least $0.81$ at some fixed physical size. The compact Abelian Wilson law violates the same comparison. Under the project inputs, §4 also gives a converse with a single fixed square. The comparison itself remains unproved for $SU(2)$. For quotient groups see [the constrained lift](LIFTED_WILSON_COMPARISON.md).

## 1. The comparison

Fix the project tuning $a_K=uL^{-K}$ and $b=\beta_K$ of the four-dimensional Wilson weight $\exp[-b\sum_p(1-\operatorname{Re}\operatorname{tr} U_p)]$, with normalised trace. Use the physical periods
$$
           R_j=16uL^j,\qquad T=R_j/4,\qquad
           N=R_j/a_K,\qquad n=N/4 .
$$
The integer factor $16$ permits exact tiling, also for the extension to a lifted theory. The proposal concerns pure $SU(2)$ with the full thermal trace on the spatial section of side $R_j$.

Take any finite partitions $\{A_i\},\{B_l\}$ by gauge-invariant events on the two spatial slices at $0,T/2$. Write
$$
 d(A,B)=\frac12\sum_{i,l}
       \left|\operatorname{Cov}(\mathbf1_{A_i},\mathbf1_{B_l})\right|.
$$
The supremum $d$ is the total variation distance between the joint distribution of the two spatial configurations modulo gauge and the product of its marginals.

For a spatial square of side $a_q=uL^{-q}$ in the fundamental representation let $W_q(s)$ be its normalised real trace translated to time $s$. Put
$$
 G_q(s)=\operatorname{Cov}(W_q(0),W_q(s)),\qquad
 D_q(s)=\frac{G_q(s)-G_q(2s)}{G_q(a_q)}.
$$
Use zero for the quotient if the denominator is zero. All displayed separations below are lattice times at late cutoffs. The reference separation $a_q$ is nonzero. In particular we never divide by the variance of a sharp loop at coincident time.

I propose that there are a fixed sufficiently fine square level $q$, a fixed nonnegative integer $h$ and a finite $C$ such that, for each $j\ge h$ and sufficiently late cutoffs at that $j$,
$$
 \boxed{\displaystyle
 d(A,B)^2\ \le\
 C\,\min_{0\le k\le j-h}
                D_q(uL^k)
 }\tag{W}
$$
for every pair of partitions. A vanishing additive error at fixed $j$, uniform in the partitions, is harmless. The **same square** must give the comparison at all the listed separations on all the tori. The offset $h$ allows the largest separation to be a small fixed fraction $1/(4L^h)$ of the time period.

The quantity tested on the right is the connected correlation of $W_q(0)$ with $W_q(s)-W_q(2s)$, relative to a short-distance measurement. For the same two disjoint squares at each separation, [the individual line and corner factors](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L135) multiply all three connected correlations by the same number. Thus $D_q$ is unchanged by that renormalisation. All the tests have $2s\le T/2$.

## 2. Why it implies the estimate

At any cutoff, reflection positivity and the positive transfer give
$$
 G_q(v)=c+\int_{(0,\infty)}
        \left(e^{-vE}+e^{-(T-v)E}\right)\,d\nu(E),
 \qquad c\ge0,\quad \nu\ge0.                                  \tag{1}
$$
Indeed pair the two off-diagonal matrix elements of the insertion in an energy basis. Equal energies contribute the centred diagonal variance after diagonalising the insertion in each eigenspace. In particular $G_q$ is nonnegative and nonincreasing on $[0,T/2]$. The intervals $[uL^k,2uL^k]$ are disjoint apart from possible endpoints. Hence for every square
$$
                 \sum_{k=0}^{j-h} D_q(uL^k)\le1 .
$$
Consequently (W) gives
$$
             \limsup_{K\to\infty} d^2\le \frac C{j-h+1}.        \tag{2}
$$
The same proof works with $C$ replaced by $C_j=o(j)$. A weaker conjecture could use a fixed finite family of squares and even choose a different member at each separation, at the cost of multiplying the right side of (2) by the size of the family.

Write $Z_l=\operatorname{Tr}\mathsf T^l$ for the partition function at $l$ time steps, where $\mathsf T$ is the positive one-step transfer on the spatial gauge fields. Let $r=Z_{2n}/Z_n^2$ and let $p_0$ be the largest normalised thermal weight at time $n$. For the joint density $p$ on the two slices with marginals $p_1,p_2$ we have
$$
 1-d\le\int\sqrt{p(x,y)p_1(x)p_2(y)}\,dx\,dy
        \le\sqrt{p_0}\le r^{1/4}.                              \tag{3}
$$
Indeed $p(x,y)=\mathsf T^{n/2}(x,y)^2/Z_n$ by gluing the two halves, and the kernel of $\mathsf T^{n/2}$ is nonnegative. The middle bound uses its operator norm after division by $\sqrt{Z_n}$, applied between the unit vectors $\sqrt{p_1},\sqrt{p_2}$. The last bound follows since $r$ is the sum of the squares of all thermal weights. Independent gauge invariance at the two ends permits the use of the quotient events in (3). Finite rectangular partitions recover the variation distance by approximation in the product sigma algebra.

In the other direction $d^2\le1-r^2$. Indeed the two densities $p(x,y)p(x',y')$ and $p(x,y')p(x',y)$ have affinity $r$, by integrating the four square roots around the doubled circle. Their total variation distance is at most $\sqrt{1-r^2}$ by Cauchy–Schwarz. Projection on $(x,y)$ gives the joint and product laws.

For the simply connected group the continuum target is
$$
 r_0(t)=\frac{Z(2t,4t,4t,4t)}{Z(t,4t,4t,4t)^2}.
$$
By (2)–(3), any fixed $j$ with $j-h+1>C/(1-0.81^{1/4})^2$ suffices for $r_0(R_j/4)\ge0.81$ on every common rectangular continuum extraction. In fact the bound holds for the cutoff lower limit. We do not require a uniqueness theorem for rectangular traces at these periods. More economically it suffices that $j-h+1>C/0.12^2$ to get the bound at a larger period, by [the half-translation calculation](HALF_TRANSLATIONS.md). This part of the argument does not use a hypothesis on which energies a square detects.

## 3. The Abelian test and possible objections

For compact $U(1)$ use exactly the same definitions, with the cosine of the holonomy for the square. At each fixed $j$ the [compact Wilson flux estimate](U1_WILSON_FLUX.md) gives $d\to1$ at the numerical couplings in the project, since $b\ge c_0\log N$. This contradicts (2) at any fixed $j$ sufficiently large. There is no group-dependent factor on either side. The contradiction does not use a model of the photon or the asymptotics of the Abelian square correlation.

Three features matter.

* The full set of joint outcomes on the left is essential to the proof (3). An isolated pair of bounded observables can miss a large number of weak contributions. For example take $k$ independent pairs of uniform signs with joint density $1+k^{-1/2}xy$ for each pair relative to product probability. The norm of conditional expectation on centred functions is $k^{-1/2}$ by the basis of sign monomials. Yet the positive kernel given by the square root of the joint density has sum of fourth powers of eigenvalues $(1-1/(2k))^k\to e^{-1/2}$. This follows by diagonalising the two-by-two kernel and taking tensor products.
* A fixed, sufficiently small fraction of the period is allowed as the largest separation. Taking a prescribed large separation could force the chosen square to see the lightest state. For instance, in a spectral comparison with $d^2$ of order $e^{-mT}$ and $D_q(s)$ of order $e^{-m_qs}$, an exponent $m_qs>mT$ by a fixed positive fraction would be an obstruction. The freedom in $h$ avoids that assumption.
* The conjecture compares collective dependence with a local measurement. Reflection positivity proves the finite sum bound but gives no lower estimate on any one of its summands in terms of $d$. No numerical input is used here.

## 4. A converse under the project inputs

Here is a check on the strength of (W). Use the [native pressure estimates](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3475) and [reflected small-square estimates](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1059) of the project. Suppose the quarter-period purity has cutoff lower limit at least $0.65$ at one fixed compatible spatial side $R_{\rm in}$. Then (W) follows for any sufficiently fine fixed $q$ and some $h,C$. The existence of such a starting side remains open. A starting bound along only one common extraction gives the converse along that extraction.

### 4.1 Exponential control at all larger sides

Use physical units for the vacuum-normalised trace $F_R(v)$. At late cutoffs the starting assumption gives $s_{R_{\rm in}}=F_{R_{\rm in}}(R_{\rm in}/2)-1\le A=0.0854$ with strict slack, by the scalar calculation in [the half translations](HALF_TRANSLATIONS.md). If the starting time was rounded, the shorter-time bound permits removing the rounding at this one fixed side. By (T6) there, on the same lattice at spatial side $S=2^iR_{\rm in}$,
$$
         s_S\le A\,\rho^{\,2^i-1},\qquad \rho=0.0813/0.0854<1.
$$
For a large $R=R_j$ choose one such $S$ with $R/18<S\le R/9$. At late cutoffs $T/2\ge S$. Subtract the infinite-lattice pressure at this cutoff. Monotonicity per volume and [the cube pressure bound](SINGLE_EVENT_INEQUALITY.md#L109) give
$$
 \log F_R(T/2)\le 18^4 J_c(S)
     \le 15\cdot18^4\big(2\log F_S(S/2)-\log F_S(S)\big)
     \le 30\cdot18^4 s_S ,
$$
where $J_c(S)$ is the subtracted log mass of the four-cube. The first inequality also follows by ending the pressure comparison at successively longer periods. Thus for some $\sigma>0$ and $C_1$ independent of $j$, at late cutoffs
$$
 F_R(T/2)-1\le C_1 e^{-\sigma R},\qquad
 d^2\le 1-r^2\le4C_1e^{-\sigma R}.                            \tag{4}
$$
The middle inequality was proved after (3). The last uses $r\ge F_R(T)^{-2}$. In particular the argument gives a uniform physical lower bound on the first excitation energy of the full transfer at large native sizes, since $e^{-(T/2)m_R}\le F_R(T/2)-1$. Its application to the infinite-volume reconstruction uses the interval and selection arguments following [(245)](CONTINUUM_BUBBLE.md#L4283).

### 4.2 A nontrivial square on the short torus

This step uses the reflected-product bounds before the infinite-volume limit. Use the ordinary Wilson law and renormalised insertions, denoting their connected function by $\widetilde G$. At any sufficiently large fixed level $q$ there are $c>0$ and $C_q<\infty$, independent of $j$, such that for all late cutoffs at that $j$,
$$
 \widetilde G_q(2a_q)-2\widetilde G_q(3a_q)+\widetilde G_q(4a_q)
            \ge c,\qquad \widetilde G_q(a_q)\le C_q .             \tag{5}
$$
To verify this use the [test $G_2$ of the reflected product](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L999). Write $a=a_q$, $d_q=B a$ with $B$ a power of $L$ comparable to $(\log q)^{80}$, and $b_q=m_\pi/(\nu q)^2>0$ as in the [square theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L891). By translation invariance the expectation of this cell test is one minus the second difference in (5) divided by $b_q$. The one-loop means cancel.

Both $T/d_q$ and $R_j/d_q$ are even integers for sufficiently large $q$. Reflect the test throughout the rectangle and shorten the unnormalised alternating product along each axis to the comparison cube of side $P_q$, with $m_q=(P_q/d_q)^4$ cells. This is exactly the [fixed-cell inequality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740), whose proof shortens one direction at a time. The absolute expectation on our rectangle $X$ is bounded by
$$
 e^{d_q^4(p_K(C_{P_q})-p_K(X))}
       \left\langle\prod_{\alpha=1}^{m_q}G_{2,\alpha}
                              \right\rangle_{C_{P_q}}^{1/m_q}.
$$
The root has cutoff upper limit tending to zero as $q\to\infty$ by [the reflected-product estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1061). The pressure exponent is bounded independently of $j,q$. Up to side $2u$ this is the [pressure telescope](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1069) costing $O(\log q/m_q)=O(1)$. From $2u$ onwards the remaining pressure drop is bounded by the fixed cube estimate of [the single-event argument](SINGLE_EVENT_INEQUALITY.md#L109) at $2u$. This proves the lower bound with $c=b_q/2$ once $q$ is fixed large enough.

For the upper bound at $a_q$ enclose the two separated squares in a cell of side $u$ with positive margins. Reflect and shorten to the fixed cube of side $2u$. The resulting array consists of disjoint loops at fixed level. The project fixed-volume bound and the same pressure comparison give $C_q$. This proof of (5) uses no starting purity assumption.

### 4.3 The square need only detect some finite energy

Divide (1) by $G_q(a)$, using the square given by (5) on the short torus. The measure $d\lambda=e^{-a E}d\nu(E)/G_q(a)$ has mass at most one. The same ratio is obtained with renormalised insertions. By (5) and the upper bound at $a$, the divided second difference is bounded below by some $c_2>0$. When $T\ge6a$ it is at most
$$
                 2\int e^{-a E}(1-e^{-a E})^2\,d\lambda(E).
$$
This follows by expanding the reflected term in (1), whose prefactor before division is $e^{-(T-4a)E}$. The integrand tends to zero both at zero and at infinity. Hence $\lambda$ assigns at least $c_3>0$ to some common interval $[E_-,E_+]$ with $0<E_-<E_+<\infty$.

For $u\le s\le T/4$, (1) now gives
$$
 D_q(s)=\int e^{-(s-a)E}(1-e^{-sE})(1-e^{-(T-3s)E})\,d\lambda(E)
            \ge c_4 e^{-E_+s}.
$$
Choose $h$ sufficiently large that $E_+/(16L^h)<\sigma$. For every tested $s$ we have $s\le R/(16L^h)$. The last lower bound therefore dominates (4) for large $j$. Increasing $h$ once more to omit the finite initial range proves (W), even with $C=1$ for that choice of $h$.

The converse explains the offset of scales. Under the listed inputs, finding (W) in this form is as hard as obtaining the starting estimate. Its potential use lies in replacing the partition-function calculation by a comparison of gauge-invariant correlations on one torus.
