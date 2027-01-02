# A correlation inequality for opposite time slices in pure Yang–Mills theory

For the subsequent comparison wholly inside one Wilson law, see [the square criterion](WILSON_SQUARE_COMPARISON.md) and [the integrated force covariance](FORCE_CORRELATION.md). Those versions do not rely on a signed plaquette difference between two periods.

28 December 2026

There are two versions. **The version with the fewest RG inputs is (F) in §5.** It involves only connected correlations of the periodic Wilson law and is tested at the required aspect ratio. Its implication uses integration by parts and the existing fixed-volume estimates. The colour-rotation version (C) uses only the tuned sequence but also needs an RG estimate for a local insertion. Neither version uses an entropy threshold or a choice of temperature from the spectrum. **Both inequalities are conjectures.**

## 1. The proposed inequality

Consider the four-dimensional pure $SU(2)$ Wilson theory. Use spatial side $N$ in lattice units and the two time periods $n=N/2$ and $2n=N$, with $4\mid N$. Use the same inverse bare coupling on both tori. Write $\langle\cdot\rangle_l$ for the expectation at time period $l$.

On the short torus take **any** finite partitions $\{A_i\}$ and $\{D_k\}$ by gauge-invariant measurements of the spatial links at times $0$ and $n/2$, respectively. Define
$$
 d_N=\frac12\sup_{\{A_i\},\{D_k\}}
   \sum_{i,k}\left|\langle\mathbf1_{A_i}\mathbf1_{D_k}\rangle_n
          -\langle\mathbf1_{A_i}\rangle_n\langle\mathbf1_{D_k}\rangle_n\right|.
$$
This is the total variation distance between the joint law and the product of its marginals. Finite rectangular partitions suffice by approximation. The physical kernel is invariant under independent gauge transformations on the two slices, so passing to the two gauge quotients preserves the distance.

For a plaquette holonomy $U$ set $s(U)=\tfrac12\operatorname{Re}\operatorname{Tr}U$. With an orthonormal basis of the Lie algebra for the invariant metric put
$$
 q(U)=\frac1{16}\sum_{a=1}^3
     \|\operatorname{Ad}_U X_a-X_a\|^2
   =\frac12(1-s(U)^2).
$$
The equality follows from $\operatorname{Tr}_{\rm ad} U=4s(U)^2-1$. The first expression measures the mean square change of an infinitesimal colour direction around the plaquette. Use that expression with a basis of the appropriate dimension when testing an Abelian group. Let $\bar q$ be the mean over all sites and six plaquette planes, counting each plaquette once. Set
$$
 \Delta_N(q)=6N^4\left(\langle\bar q\rangle_{2n}
                                  -\langle\bar q\rangle_n\right).
$$

Fix the renormalised coupling and a physical reference length $R_*>0$. At every fixed compatible physical side $R\ge R_*$ take the tuned cutoff limit $N=R/a_K\to\infty$. The proposal is that there is a finite $C>0$ independent of $R$ such that
$$
 \boxed{\displaystyle
 d_N^2\ \le\ C\,\big(1+\log(R/R_*)\big)\,\Delta_N(q)+o_R(1).
 }\tag{C}
$$
Here $o_R(1)$ tends to zero at each fixed $R$, uniformly in the partitions. No rate uniform in the spatial volume is required. In the argument with the scalar RG estimates it suffices to use the dense compatible sizes $R/u\in4\mathbb Z[1/L]$ of the straight grid. The logarithm permits a loss increasing linearly with the number of physical RG steps.

The sign concerns a subtraction. A lower bound on the mean of the commutator squared on a single torus, such as the local bound at [(536)](CONTINUUM_BUBBLE.md#L8973), gives no such sign. The conjecture says that failure of independence of the two slices forces an increase in mean square colour rotation when the time circle is doubled.

## 2. Exact finite-cutoff identities

Let $T$ be the positive Wilson transfer, $K$ the kernel of $T^{n/2}$, $Z_l=\operatorname{Tr}T^l$, and $r=Z_{2n}/Z_n^2$. The face density relative to product Haar measure is $p(x,y)=K(x,y)^2/Z_n$. For two independent copies let
$$
 B=\sqrt{\frac{p(x_1,y_2)p(x_2,y_1)}{p(x_1,y_1)p(x_2,y_2)}}.
$$
All denominators are positive at finite bare coupling. Direct integration gives
$$
 \mathbb E B=r,\qquad \mathbb E B^2=1,\qquad
 \operatorname{Var}B=1-r^2.                                      \tag{7}
$$
Indeed the four kernels in the first integral form $\operatorname{Tr}K^4$. In the second the two $y$ variables have just been exchanged. This is the exact microscopic form of the [comparison of face laws](LATTICE_MASS_GAP.md#L8652).

Let $Q$ be the sum of $q$ over both short tori. Weighting their face density by $B$ and dividing by $r$ joins the four half-period kernels. For a single insertion, the expectation on either half of a short circle conditioned on its endpoints is unchanged by this weight. The two possible directions of a half give the same contribution after reflection for the plaquette sum, with half weights for spatial faces at the cuts. Consequently
$$
 \operatorname{Cov}(B,Q)=r\,\Delta_N(q).                         \tag{8}
$$
Equivalently, differentiate the four-kernel integral with both copies perturbed by the same plaquette source. Every one of its four factors is differentiated once. The two equal copies of each uncrossed half in the conditional action sum give the same four contributions after interchanging $y_1,y_2$ in half of them. In this sense (C) is a comparison of connected correlations. Neither the definition of $d_N$ nor the measurement of $\Delta_N(q)$ requires generating the variable $B$.

The following inequalities have no dependence on the dimension of a face:
$$
             1-r\ \le\ 4d_N,\qquad d_N^2\ \le\ 1-r^2.            \tag{9}
$$
For the first, compare the two product densities in (7) through the product of the four individual marginals. Each comparison costs at most $2d_N$ in total variation. The Hellinger affinity is at least the integral of the minimum. For the second, projecting onto $x_1,y_1$ gives the joint law and the product law. Total variation between the two full densities is at most $\sqrt{1-r^2}$ by Cauchy–Schwarz applied to the sum and difference of their square roots.

For the fundamental Wilson cost $s_{\rm W}=1-s$ one has exactly
$$
     \Delta_N(s_{\rm W})=\partial_b \log(Z_n^2/Z_{2n}) .         \tag{10}
$$
The factor is $6N^4$, since the two short volumes add to $N^4$. See also [the normalisation correction F609](PLAQUETTE_NORMALISATION.md). The colour observable differs from this action by
$$
            s_{\rm W}-q=\tfrac12(1-s)^2 .                        \tag{11}
$$
Equality of the two responses at finite cutoff is neither asserted nor needed.

## 3. RG input and the implication

Write $D(R)$ for the continuum limit of $\log(Z_n^2/Z_{2n})$ on this geometry. Take a common subsequence of rectangular masses as in [the pressure comparison](LATTICE_MASS_GAP.md#L8874). The two inputs concerning the sources are
$$
 \Delta_N(s_{\rm W})\longrightarrow-\gamma R D'(R),\qquad
 \Delta_N\big(\tfrac12(1-s)^2\big)\longrightarrow0,\qquad
 \gamma=\frac{\log M}{\Delta}>0 .                               \tag{12}
$$
The first follows by differentiating the bare shift $R\mapsto R e^{-\gamma z}$ of [(68an.287)](LATTICE_MASS_GAP.md#L9180). The second uses the same estimates for an insertion with vanishing constant and quadratic curvature coefficients. I use the scalar RG estimates in the working notes as inputs.

* The extra plaquette source $v=\tfrac12(1-s)^2$ is bounded on the group, has finite range and has a holomorphic extension on the regular chart by the trace and inverse trace. Its value and all terms of degree two in a constant curvature vanish, including for simultaneous fluxes in different planes. Thus the initial strength change is zero. A source $zv$ costs $O(|z|)$ in the ordinary list norm. At an exceptional plaquette its real cost is at most $2|z|$, absorbed in the same local reserve as the [more general scalar source](LATTICE_MASS_GAP.md#L9191).
* In [(68an.259)](LATTICE_MASS_GAP.md#L8734) start with $s_0=0$ for the strength difference and $d_0=O(|z|)$ for the list difference. Iterating the contracting inequality and summing the first gives, with $x_i$ the running strengths,
$$
 \max_i s_i \le C |z| \sum_i2^{-i}x_i^{-1/8}
             + C\max_i s_i \sum_i x_i^{-9/8}.
$$
  The last coefficient can be made less than $1/2$ by the choice of the weak stop. The first sum tends to zero by bounded convergence. The list difference at every fixed distance from the end tends to zero as well. For the finite-volume corrections, begin $l$ steps from the end, use the absolute bound $C e^{-cM^l}$ there and then the last inequality of (68an.259). Send the cutoff to its limit first and then $l$ to infinity.
* At a fixed physical stop each of the two rectangles has bounded site count. Extensive constants cancel. With the common complex source disc and lower bound on the real reduced masses used in [(68an.287)](LATTICE_MASS_GAP.md#L9189), Cauchy's formula gives the second limit in (12). Simply discarding a quartic term one plaquette at a time would not justify this limit.

By (9)–(12), (C) implies
$$
 -\gamma R D'(R)\ \ge\
 \frac{(1-e^{-D(R)})^2}{16 C(1+\log(R/R_*))}.                  \tag{13}
$$
The scale regularity used in (68an.287) extends this from compatible sizes to all $R\ge R_*$. In particular $D$ is nonincreasing. A positive limiting value would force an infinite decrease by integration against $dR/R$. Hence $D(R)\to0$.

## 4. Returning to the requested aspect ratio

The preceding calculation uses time equal to half a spatial side because this is the geometry of the existing RG source argument. We need time equal to a quarter. The following direct comparison uses only positivity of the transfer in the four directions.

Keep time $t$ fixed. Start at spatial sides $(2t,2t,2t)$ and double the spatial sides one at a time. Write $A$ for the current log inverse purity and $A'$ for its value after doubling one remaining side $2t$. For the same spatial section let $A_2$ be the log inverse purity at time $2t$. Then
$$
 A'\le 2A+A_2.
$$
Indeed, suppress the two spectator lengths and let $J=\log Z$. The exact difference $A'-2A$ is
$$
 -2\big(2J(t,2t)-J(t,4t)\big)
       +\big(2J(2t,2t)-J(2t,4t)\big).
$$
The first bracket is nonnegative by transfer in the spatial direction. The second is $A_2$ by interchanging the two equal lengths before doubling.

Set $x=e^A-1$ and let $p_i$ be the probabilities at time $t$. At double time they are $p_i^2/\sum p_i^2$. Hence
$$
 1-e^{-A_2}=\frac{2\sum_{i<k}p_i^2p_k^2}{(\sum_i p_i^2)^2}
        \le \frac{x^2}{2},\qquad
 e^{A'}-1\le f(x)=\frac{2x+3x^2/2}{1-x^2/2}\quad(x<\sqrt2).
$$
In particular $e^{D(2t)}-1\le1/40$ suffices, since $1/(1+f^{\circ3}(1/40))>0.813$. Thus (C) gives $r_0(t)\ge0.81$ at a finite physical size. In fact (13) implies $r_0(t)\to1$ for this simply connected theory. No assertion on the gap follows until the hypothesised correlation estimate is established.

## 5. An alternative using only ordinary Wilson correlations

Here we can take the two periods to be $n\simeq N/4$ and $m=N$. The essential comparison works for **any** integer $m\ge2n$. Take $n$ even and define $d_{n,N}$ on this short torus exactly as in §1. Use the complete periodic law for each measurement.

### A local identity

Let $S=\sum_p(1-s_p)$ be the Wilson action without $b$, and $D_e^a$ the left Lie derivatives at a positive link $e$, with an orthonormal basis in a fixed invariant metric. Write $C_F$ and $C_A$ for the positive quadratic Casimirs of the defining and adjoint representations in that metric. In $SU(k)$ with anti-Hermitian generators normalised by $-\operatorname{Tr}X_aX_b=\delta_{ab}/2$ they are $(k^2-1)/(2k)$ and $k$. Define the local variance per site
$$
 {\cal B}_l=\frac{b}{2C_F\,lN^3}
     \sum_e\sum_{a<c}\operatorname{Var}_{l}
                            \big([D_e^a,D_e^c]S\big).
$$
The derivative in one summand sees only the six incident plaquettes. Components transform covariantly at the base of the link. Their means vanish, and the sum over the orthonormal directions is gauge invariant. For $U(1)$ keep $C_F>0$ and take the empty sum to be zero.

For a simple group with the indicated irreducible defining representation one has exactly
$$
             {\cal B}_l=6 C_A\,\langle\bar s\rangle_l .            \tag{14}
$$
Indeed the structure constants give $\sum_{a<c}|[D_e^a,D_e^c]S|^2=(C_A/2)\sum_a|D_e^a S|^2$. The first derivative has mean zero by Haar integration by parts. The second integration by parts gives
$$
 b\sum_{e,a}\langle|D_e^a S|^2\rangle_l
   =\sum_{e,a}\langle(D_e^a)^2 S\rangle_l
   =4 C_F\sum_p\langle s_p\rangle_l.
$$
Each plaquette contains four links. This proves (14), including the sign. In particular (14) is a Casimir identity. It supplies no sign for a difference of volumes. For a simple group the force formulation has exactly the same content as a bound on a Wilson plaquette subtraction.

### The proposed comparison

Put $R_j=2uL^j$, $N=2L^{K+j}$ and take $n$ to be the largest even integer at most $N/4$, $m=N$. Write $\beta_K=g_0(K,\bar g)^{-2}$. As in [the entropy argument](THERMAL_COVARIANCE.md), choose the infinitely many $K$ with $\beta_K-\beta_{K-1}\ge b_-/2$, where $b_->0$ is the lower linear coefficient in [the coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L962). No monotonicity of the full sequence is assumed.

For pure $SU(2)$ I propose that some $C>0$ independent of $j,K$ satisfies
$$
 \boxed{\displaystyle
  d_{n,N}^{\,2}\ \le\
       C(1+j)\, 2nN^3\big({\cal B}_n-{\cal B}_m\big)
       +\epsilon_{K,j}.
 }\tag{F}
$$
Use every fixed $j\ge0$ and $b\in[\beta_{K-1},\beta_K]$, with $\epsilon_{K,j}\ge0$ tending to zero at fixed $j$ uniformly on this interval. In particular (F) is a family of inequalities for sums of absolute connected correlations of indicator functions with a common right-hand side. It has no partition function in its statement. An exact finite-cutoff bound with zero error would suffice. One can replace $1+j$ by any positive sequence whose reciprocals have divergent sum.

### Implication without a continuum derivative or an adjoint-source estimate

At fixed $N,n,m$ let $p_i$ be the normalised transfer weights at time $n$, $r=\sum_i p_i^2$, $D=-\log r$ and $\alpha=m/n\ge2$. Put
$$
 A=2\log Z_n-\frac2\alpha\log Z_m
   =-\frac2\alpha\log\sum_i p_i^\alpha.
$$
By the decreasing sequence norms and Jensen's inequality for the law $p_i$,
$$
 r^{\alpha-1}\le\sum_i p_i^\alpha\le r^{\alpha/2},
 \qquad D\le A\le 2(1-1/\alpha)D\le2D.                            \tag{15}
$$
All bulk constants cancel. Differentiation at fixed geometry and (14) give the exact finite-lattice formula
$$
 C_A\,\partial_b A
     =2nN^3({\cal B}_n-{\cal B}_m)
     =12 C_A n N^3\big(\langle\bar s\rangle_n-\langle\bar s\rangle_m\big).
                                                                    \tag{16}
$$
Choose any $\delta>0$. Whenever $A\ge\delta$, (9) and (15) give
$$
 d_{n,N}^{\,2}\ge a_\delta=\frac{(1-e^{-\delta/2})^2}{16}.
$$
For each $j$ take $K$ large enough that $\epsilon_{K,j}\le a_\delta/2$. Then (F) forces $\partial_b A\ge a_\delta/(2C C_A(1+j))$ throughout the part with $A\ge\delta$. Starting from the upper endpoint and decreasing $b$, once the value drops below $\delta$ it cannot cross back up. Thus
$$
 A(\beta_{K-1})\le\max\left\{\delta,\,
       A(\beta_K)-\frac{a_\delta b_-}{4C C_A(1+j)}\right\}.       \tag{17}
$$
The same number of sites at the two couplings gives exactly the two physical sides $R_{j+1}$ and $R_j$ since $Na_{K-1}=R_{j+1}$ and $Na_K=R_j$. Only the endpoints are sent to the continuum. By the [fixed-volume spectral limit](FINITE_VOLUME_MASS_GAP.tex#L57) and its [shorter-time bound](FINITE_VOLUME_MASS_GAP.tex#L85), (17) holds for the corresponding continuum values $A_{j+1}$ and $A_j$. In particular the rounding of $n$ is harmless since $n/N\to1/4$ at both endpoints.

The sum of the decrements diverges at fixed $\delta$. At some finite $j$, $A_j\le\delta$. With $\delta=-\log(0.81)$, (15) gives $r_0(R_j/4)\ge0.81$. In fact $A_j\to0$ by taking arbitrary $\delta>0$. The possible cutoff threshold depending on $\delta,j$ causes no diagonal-limit issue, since (17) is passed to the limit separately at each fixed $j$.

## 6. Tests and limitations

### The compact Abelian Wilson law

For $U(1)$ the adjoint rotation in (C) is the identity and the derivatives in (F) commute. Both right-hand sides therefore vanish up to the allowed errors. One must still check that the left side survives the limit.

The [electric-flux argument](U1_WILSON_FLUX.md) gives $d_{n,N}\to1$ when $n/N$ stays in a compact positive interval and $b\ge c_0\log N$ for any fixed $c_0>0$. This includes evaluating the Abelian law at the same numerical couplings used in (F), since at each fixed $j$ the coupling window implies $b\ge c_0\log N$ eventually. Thus the Abelian comparison fails by order one. This is a test of a proposed inequality across groups. It does not identify the asymptotically free tuning with the physical renormalisation prescription for electromagnetism.

### Why the sum over a partition matters

It would be easier to estimate the largest single connected correlation of two bounded observables. This replacement loses the implication in general. Consider $k$ independent copies of the symmetric law of two signs with density $1+\rho xy$ relative to independent uniform signs, with $\rho=k^{-1/2}$. Each face has uniform marginal. Monomials in the signs diagonalise conditional expectation, whose eigenvalues on the nonconstant monomials are $\rho^{|I|}$ for nonempty $I$. Thus every connected correlation of two observables of sup norm at most one is at most $\rho$ in absolute value.

For one pair the positive kernel $\sqrt{1+\rho xy}$ has eigenvalues $(\sqrt{1+\rho}\pm\sqrt{1-\rho})/2$ under normalised counting measure. Their fourth powers sum to $1-\rho^2/2$. For the $k$ pairs the purity in (7) therefore tends to $e^{-1/2}<0.81$. This is even a positive transfer example, by taking the displayed kernel as a half-period transfer. The example only rules out using an individual correlation in the general passage to (9).

### Why the order of limits matters

At a fixed compatible finite lattice, a uniform version of (F) for all arbitrarily large $b$ with fixed constant would face a contradiction. On the half-period geometry of [(546)](CONTINUUM_BUBBLE.md#L9176), $D=(3/2)\log b+\log\log b+O_N(1)$ as $b\to\infty$ in the fixed-size calculation. Thus $d$ stays bounded below while any fixed positive lower bound on $\partial_bD$ would give linear growth. This check applies to the half-period version $m=2n=N$ and does not differentiate an asymptotic remainder. The coupled limit and the possible dependence of $C$ on the physical reference coupling are essential.

### What the published lattice data can test

The [earlier local numerical comparison](LATTICE_MASS_GAP.md#L19327) uses measured spectral levels. Omitted positive weights prevent converting those partial sums into lower bounds on purity. A different test of (16) is possible with the matched periodic Wilson ensembles in [Boyd et al., Tables 4–5](https://arxiv.org/pdf/hep-lat/9602007#page=31), obtained on the 256-node QUADRICS machine. These are $SU(3)$ data, relevant to the proposed extension. The relevant observable is the mean of the two trace columns in the short box minus the trace in the symmetric box, at identical $b,N$. For $m=N=4n$ the following are the central values after multiplying by $12nN^3$.

| $N$ | $b$ | $\partial_b A$ | Upper estimate for propagated standard error |
|---:|---:|---:|---:|
| 16 | 5.650 | $-1.97$ | 9.94 |
| 32 | 6.000 | $-1.26$ | 17.35 |
| 32 | 6.040 | $54.42$ | 16.72 |
| 32 | 6.100 | $511.97$ | 17.36 |
| 32 | 6.200 | $432.07$ | 14.92 |
| 32 | 6.800 | $70.46$ | 10.34 |

The error column assumes independent ensembles for the two boxes and uses the sum of the two short-box standard errors divided by two to bound the error of their mean. For instance, at $b=6.000$ the difference is $-0.4\cdot10^{-6}$, smaller than the quoted error $3.9\cdot10^{-6}$ on the symmetric lattice alone. Thus the negative central value gives no reliable adverse sign. The positive values farther up the table do not test the strength of (F), since the joint face law was not measured.

The high-statistics $SU(2)$ calculations of [Caselle, Nada and Panero, Table 2](https://arxiv.org/pdf/1505.01106#page=7) use $60^3\times5$ with $32^4$ subtraction and $72^3\times6,8$ with $40^4$ subtraction. They change the spatial section, so those subtractions do not give (16). The [Jarzynski calculation](https://arxiv.org/pdf/1604.05544#page=25) likewise uses $72^3\times6$ and $40^4$. Replacing a finite spatial box by an infinite one in this comparison would itself require a finite-size error estimate.

The outstanding mathematical problem is the lower bound on the **difference** of the local variances relative to the correlations of the two slices. The group factor in (14) alone gives no such lower bound. In particular, adding a decoupled Abelian photon to a non-Abelian theory would leave the photon correlations while contributing no commutator variance. The hypothesis concerns a pure simple gauge group.
