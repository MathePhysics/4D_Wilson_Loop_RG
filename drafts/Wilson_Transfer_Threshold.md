# A quantitative consequence of the lifted Wilson exchange

This is conditional on the rectangular trace and magnetic projection inputs of the Wilson drafts, and on (601), which remains unproved. The quantitative point is that one can propagate the exponential rate in (591) directly to the ordinary thermal traces. There is no need to pay the large constant $B_k$ in (280) for this implication.

## Input at one physical size

Take $G$ as in the finite-volume construction, $\Gamma=\ker(\widetilde G\to G)$ and $g=|\Gamma|^3$. Let $Z(X)$ be the ordinary continuum partition function in bulk units. On the common extraction let $L(X)=gZ(X)\Pr_X(0)$ be the constrained lifted mass with all six corrected periods zero. See [the lift count](FINITE_VOLUME_MASS_GAP.tex#L306) and [the comparison of the magnetic classes](CONTINUUM_BUBBLE.md#L9972). For a simply connected group $L=Z$. Use the original tuning at every period. The bulk terms cancel from the following ratio.

Assume that at some $t_0>0$, with $R_0=4t_0$,
$$
       p=\frac{L(2t_0,R_0,R_0,R_0)}{L(t_0,R_0,R_0,R_0)^2}
                  \ge \frac{81}{100}.                             \tag{1}
$$
This is [the input (601)](CONTINUUM_BUBBLE.md#L10014). It is the purity $\sum_i p_i^2$ of the normalised time-transfer weights of the lift, including multiplicities. The [fixed spatial volume exchange](FINITE_VOLUME_MASS_GAP.tex#L483) allows much longer times and does not prove (1).

Under these inputs the positive energy spectrum of the reconstructed theory in every selected state starts at or above
$$
     \gamma_0=\frac1{2t_0}\log\!\frac{0.119}{0.490^3}>0 .           \tag{2}
$$
The comparison is within a common rectangular extraction giving the Wilson limit in question. It does not assert a uniform value of $t_0$ over unrelated limits.

## Propagating the rate

Put $T_j=3^jt_0$, $R_j=4T_j$, and let $u_j$ be the sum of ratios of the remaining weights to the largest weight in the lifted trace at $(T_j,R_j,R_j,R_j)$. The largest normalised weight is at least $p$ at the starting size, so $u_0<1$. From $p\le(1+u_0^2)/(1+u_0)^2$,
$$
      u_0\le \frac{1-p}{p+\sqrt{2p-1}}\le
           \frac{19}{81+10\sqrt{62}}<0.119 .
$$
Use the [tripling estimate (591)](CONTINUUM_BUBBLE.md#L9821) in its [lifted version](CONTINUUM_BUBBLE.md#L10020). With $a=0.119$ and $\theta=0.490^3/a<1$ it reads
$$
       u_{j+1}/a\le\theta (u_j/a)^3,\qquad
       u_j\le a\,\theta^{(3^j-1)/2}(u_0/a)^{3^j}
                \le C e^{-\gamma_0 T_j}.
$$
One can replace $\gamma_0$ by $\gamma_0+t_0^{-1}\log(a/u_0)$ if $0<u_0<a$ is known.

For the rectangular pressure use the ordinary and lifted power traces as in the proof of (601), first on commensurable lengths. The bulk-subtracted pressure $\log L(X)/|X|$ is nonnegative and decreases in each side. The log slope $\sigma_j$ at infinite time on the spatial cube of side $R_j$ is nonnegative. By [the first inequality of (235)](CONTINUUM_BUBBLE.md#L4113) on the lift and the squaring of transfer weights,
$$
       0\le R_j\sigma_j\le \log L(R_j,R_j,R_j,R_j)
                         \le 30\log(1+u_j^2).
$$
In particular at the **shorter** time $T_j$,
$$
   0\le\log L(T_j,R_j,R_j,R_j)
      =T_j\sigma_j+\log(1+u_j)\le C e^{-\gamma_0 T_j}.
$$
For an arbitrary large spatial side $B$ choose $j$ with $4T_j\le B<12T_j$ and write $T=T_j$. Pressure monotonicity, with a bounded volume ratio, gives
$$
     1\le L(X)\le 1+O(e^{-\gamma_0 T})
$$
for $X=(nT,B,B,B)$, $n=1,2,3$, and for the boxes obtained from these by doubling time and then any one spatial side. This use of $T$ as the observation time, while $B/T$ remains bounded, retains the rate in (2).

## Returning to all magnetic classes

Write $r_i(X)=L(2_iX)/L(X)^2$, with $2_i$ doubling side $i$. The [character-block inequalities and Fourier averaging in (599)–(600)](CONTINUUM_BUBBLE.md#L9981) give, for $Y=2_0X$,
$$
     g L(X) r_0(X)(r_1(Y)+r_2(Y)-1)
               \le Z(X)\le gL(X).
$$
All three ratios differ from one by $O(e^{-\gamma_0 T})$. Hence the **ordinary** partition functions obey
$$
                  Z(nT,B,B,B)=g+O_g(e^{-\gamma_0 T}),
                     \qquad n=1,2,3.                             \tag{3}
$$
The bounds are uniform in $B/T$ on the indicated interval. Prove them first for rational multiples of $t_0$, then use continuity of the ordinary rectangular masses for general $B$. No continuity of the lifted labels at irrational lengths is required.

If $q_i$ are the ordinary weights at time $T$ including the bulk subtraction, (3) gives
$$
          \sum_i q_i(q_i-1)^2=Z(T)-2Z(2T)+Z(3T)
                             =O_g(e^{-\gamma_0 T}).
$$
The total weight at $q_i\le1/2$ is bounded by four times this number. The count above $1/2$ is bounded by $2Z(T)$, each of these weights is $1+O_g(e^{-\gamma_0 T/2})$, and their count must therefore equal $g$ for all sufficiently large $B$. In excitation units, dividing by the largest weight, the tail above the first $g$ indices has total mass $O_g(e^{-\gamma_0 T})$ at time $T$. Each tail energy is at least $\gamma_0-O_g(1/T)$.

The leading weights in excitation units tend to one uniformly for times between $B/2$ and $B$, since $B/T<12$. The tail there tends to zero in trace norm since $B/2\ge T$. These are the [estimates (245)](CONTINUUM_BUBBLE.md#L4282) for every fixed $0<\mu<\gamma_0$, with $g$ leading levels. In particular splitting among those levels at finite volume is allowed.

For clarity, one first passes the transfer and interval bounds at fixed $B$. For a fixed positive-time list combination $F$ in a time interval of width $b$ and gap $t>0$, the two remaining heat lengths in its reflected trace are $t$ and $B-2b-t$. The uniform interval bound applies since the vacuum-normalised trace at $B$ tends to $g$. Replace the longer heat by the leading projection with error $o(1)$, then the shorter with error $O_F(e^{-\mu t})+o(1)$. The common leading term is independent of $t$. Compare two fixed gaps, take the given infinite-volume limit and then send the larger gap to infinity. This bounds the positive-energy Laplace transform by $C_F e^{-\mu t}$. Spectral positivity and density exclude energies in $(0,\mu)$. For each list, integration of a nonnegative continuous energy multiplier compactly supported in this interval gives a continuous nonnegative function of the selected state, by uniform approximation with polynomials in $e^{-H}$. Its average is zero, so it vanishes in every state by [full support of the mixing law](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1574). Let $\mu$ increase to $\gamma_0$.

This route supplies the missing physical length independently of (AL). Its unproved dynamical step is (1). Replacing $L$ by $Z$ for all gauge groups is obstructed by [the flux comparison (596)](CONTINUUM_BUBBLE.md#L9886).
