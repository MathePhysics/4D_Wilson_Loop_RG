# Joint information in successive Euclidean increments

Use the [selected stationary row](../10-Time-faces/YM4_Remote_Face.md#passage-to-the-selected-heat-semigroup) and the [parallel planes](YM4_Parallel_Planes.md) of the Wilson construction. The observation $\mathcal B_\epsilon$ includes **all** links in the prescribed neighbourhoods of finitely many parallel spatial planes in fixed bounded space and time windows. Use the probability completions of bounded cutoff readings, retaining their discontinuous parts when conditioning. The time window can be arbitrarily long but is fixed. Choose a fixed $b>0$ in the dense mesh. For $h=b/n$ along compatible subdivisions put
$$
 Z=Z_h(v)=(V_{(j+1)h}v-V_{jh}v)_{0\le j<n}.
$$
Here $v$ is the time-zero function of a finite-energy column continuous under spatial translations in form norm, and $V$ translates in Euclidean time in the probability space. The vector is **not** divided by $\sqrt h$. Its squared norm has expectation converging to $2b\,e(v)$. All limits with $h$ fixed are after the ordered Wilson limits. In particular the observation of all $n$ increments uses the same configuration.

The following positive matrix satisfies
$$
   \lim_{\epsilon\downarrow0}\limsup_{h\downarrow0}
   \mathbb E\,\left\|\mathbb E[ZZ^*\mid\mathcal B_\epsilon]\right\|_{\rm HS}=0 .
                                                               \tag{1}
$$
The trace has a generally nonzero limit. This controls a different quantity from the conditional mean in the parallel plane calculation. For instance if $Z'$ is a second draw conditionally independent of $Z$ given the observations, the **square** of the conditional Hilbert–Schmidt norm is the conditional mean of $|\langle Z,Z'\rangle|^2$.

Here are two consequences for additional data $J$ which can depend on the increments, the cutoff and all the other links. A single $J$ is given for the whole time interval.

* If the number of values of $J$ is bounded independently of $h,\epsilon$, then
$$
  \lim_{\epsilon\downarrow0}\limsup_{h\downarrow0}
               \mathbb E\|\mathbb E[Z\mid\mathcal B_\epsilon,J]\|^2=0 .       \tag{2}
$$
* The same holds if the mutual information of $Z$ and $J$ conditional on $\mathcal B_\epsilon$ stays bounded. In fact only uniform absolute continuity of the joint law with respect to the law decoupling them conditionally on $\mathcal B_\epsilon$ is needed. This version also applies to observations with unbounded ranges.

There is no requirement on the rate of approximation of $v$ by a Wilson restart. For the first assertion about $J$, a fixed choice of the number of possible values can be made after choosing any fixed observation geometry. The estimates do not treat a different freely chosen record at every increment as a single such record.

## The temporal calculation

First use bounded row functions $v$ with bounded $Hv$. We use the limiting stationary transition $T(t)$ also on the full continuous row space. For clarity the Markov identities used here are finite-time identities. In the chain representation, a bounded selected reading is represented against the positive weight $\omega_{0,n}$ of [the simultaneous probability construction](YM4_Euclidean_Planes.md#selection-and-the-probability-space). At any one fixed time its translate differs from $\omega_{0,n}$ by $o(1)$ in the unweighted second norm. Thus for bounded functions the two factors of the weight can be moved to a conditioning time at a cost $o(1)$ by Cauchy–Schwarz. Conditional expectation to that time uses the original stationary transition. Equivalently, the step from time zero to fixed $t$ on a bounded row function $f$ intertwines the weighted embedding since
$$
 \|\mathsf P^k(\omega_{0,n} f)-\omega_{0,n}\mathsf P^k f\|_{2,p}
 \le\|f\|_\infty
     \big(\mathbb E_p|\omega_{0,n}(X_k)-\omega_{0,n}(X_0)|^2\big)^{1/2}.
$$
The same observation gives reversal. Products of finitely many bounded readings and ordinary norm limits give the identities below. We use the probability realisation, so a bounded row function means bounded with respect to the selected row law.

Write $\Delta_j=Z_j$, let $\mathcal F_j$ be the history up to time $jh$ and set
$$
  r_j=V_{jh}(T(h)v-v),\qquad d_j=\Delta_j-r_j .
$$
These are a predictable term with $|r_j|\le h\|Hv\|_\infty$ and martingale differences. The bound follows by integrating the semigroup derivative. All moments of $\sum_{j<2n}|\Delta_j|^2$ are bounded independently of $h$ (use the same definition on the enlarged interval). Indeed every partial sum of consecutive $d_j$ is bounded by $C=2\|v\|_\infty+2b\|Hv\|_\infty$. The conditional expectation of the remaining sum of $|d_j|^2$, starting at any mesh time before $2b$, is at most $C^2$ by martingale orthogonality. In a positive integer power of the sum, order the indices and condition the last strictly later index, summing it over its range. Repeated indices cost at most $C^2$ per extra factor. This bounds the moments of the sum of the squares, and the drift costs at most $2bh\|Hv\|_\infty^2$ in squared norm.

The important estimate is uniform over the **different** shifts $0\le k<l\le n$:
$$
     \mathbb E\left|\sum_{j<n}\overline{\Delta_{j+k}}\Delta_{j+l}\right|^2
                              =o(1).                             \tag{3}
$$
The later increment can be replaced by $d_{j+l}$ with a second norm error $O(\sqrt h)$ by Cauchy–Schwarz. The earlier increment is predictable for the later one. Orthogonality of the resulting differences therefore reduces the squared norm to a sum bounded by
$$
       2n\,\mathbb E|\Delta_0|^2|\Delta_{l-k}|^2+O(h^2).
$$
Put $g_h=T(h)|v|^2-|v|^2-2\operatorname{Re}(\bar v(T(h)v-v))$. It is the conditional second moment of a single increment given its starting row. By reversal it also serves at the ending row. The displayed expectation is exactly
$$
               \langle g_h,T((l-k-1)h)g_h\rangle\le\|g_h\|_2^2.
$$
For adjacent increments one uses the identity at zero. For every finite-energy function $f$, $\|(T(h)-1)f\|_2^2=o(h)$ by spectral dominated convergence. This applies to $v$ and $|v|^2$, the latter by the increment bound for products of bounded row functions. It follows that $\|g_h\|_2^2=o(h)$, proving (3). This step requires no absence of jumps and no fourth-moment rate for a single increment.

Write $Y=ZZ^*$, $m=\lceil n^{1/4}\rceil$ and $A=m^{-1}\sum_{k=0}^{m-1} V_{kh}$. In the probability second norm of Hilbert–Schmidt matrices,
$$
              \|A^*Y\|_2^2=\|AY\|_2^2=o(1).                       \tag{4}
$$
Indeed each off-diagonal term is (3) and the diagonal costs $O(1/m)$ by the moment estimate. The two averages have the same squared norm since the time translations commute. Also $\|(U_u-1)Y\|_2$ is uniformly small at small spatial displacements $u$. For the vector of increments the second norm squared of the difference is at most $2b\,e((U_u-1)v)$. Interpolate with the uniform sixth moment for its norm to get convergence in fourth norm, then expand the matrix difference.

## Use of the Wilson transfers

Let $p=\mathbb E[Y\mid\mathcal B_\epsilon]$ and $p'=(1-A)^2p$. The probability second norms satisfy $\|p'\|_2\le4\|p\|_2$, and by (4)
$$
                 \langle Y,p'\rangle=\|p\|_2^2+o(1).
$$
Choose $N$ fixed small spatial translations $u_i$ normal to the planes, making the translated plane sets pairwise disjoint. For all sufficiently small $\epsilon$, distinct translates have fixed positive clearances. Every entry of $p$ is bounded by $4\|v\|_\infty^2$. Apply [the separated translation estimate (4)](YM4_Parallel_Planes.md#returning-to-the-selected-probability) in order four to each entry. Bounded approximations and clipping allow the completed observations. Each occurrence of $1-A$ produces an averaged difference of length at most $mh$. With two on each side,
$$
 \left|\langle U_{u_i}p',U_{u_j}p'\rangle\right|
                \le C n^2(mh)^4=o(1)\qquad(i\ne j).               \tag{5}
$$
The factor $n^2$ pays for **every** matrix entry. The constant is independent of the link functions. At fixed $h$ only finitely many applications of the transfer bound are needed. Taking the spatial translations so small that the second norm change of $Y$ is below $\eta$, pairing their average against $Y$ gives
$$
 \|p\|_2^2
       \le 4\eta\|p\|_2+
         \|Y\|_2(4 N^{-1/2}\|p\|_2+o(1))+o(1).
$$
Take the indicated limits in $h,\epsilon$, then $N\to\infty$ and $\eta\downarrow0$. This proves even convergence in second norm for this class of $v$.

For a general $v$ first take bounded radial clips and then short averages of $T(t)$ on those clips. The clips converge in form norm by the two-increment inequality for a metric projection onto a disc and lower semicontinuity. The averages converge in that norm and have bounded generator by the end difference formula. Spatial continuity of the clips in ordinary second norm follows from contraction. After a fixed positive averaging length, spatial continuity in form norm follows from the bounded energy multiplier of the average. For the resulting approximants $w$,
$$
 \mathbb E\|Z_h(v)-Z_h(w)\|^2\le 2b\,e(v-w).
$$
Consequently the matrices approximate in first norm uniformly in $h$, by expanding their difference. This proves (1) and also uniform integrability of $\|Z_h(v)\|^2$. In using the actual selected Wilson columns the row identification and its restart limits precede these operations.

## Additional observations

Abbreviate $B=\mathcal B_\epsilon$ and $p=\mathbb E[ZZ^*\mid B]$. For an outcome $j$ of $J$ with nonzero conditional probability $q_j$ write $m_j=\mathbb E[Z\mid B,J=j]$. Conditional Jensen gives $q_j m_jm_j^*\le p$. Thus
$$
  \mathbb E\|\mathbb E[Z\mid B,J]\|^2
            \le |\operatorname{range}(J)|\,\mathbb E\|p\|_{\rm HS}.
$$
For finite-valued outcomes the calculation is directly in the completed probability space. A cutoff-dependent finite partition gives just such outcomes by taking indicator functions.

For the information assertion take any unit-ball vector $u(B,J)$. In the law in which $Z,J$ are drawn independently given $B$, the expectation of $|\langle Z,u\rangle|^2$ is at most $\mathbb E\|p\|_{\rm HS}$. The probability of exceeding any fixed positive threshold therefore tends to zero. In the true law the same follows from uniform absolute continuity. In particular for relative entropy at most $C$ an event of reference probability $q<1$ has probability at most $(C+\log 2)/\log(1/q)$, by passing to the two outcomes of the event. Taking $u$ along $\mathbb E[Z\mid B,J]$ and using uniform integrability gives (2), first in first norm and then in second by conditional Jensen and uniform integrability. One may equivalently work with finite partitions of the extra data, with a uniform information bound, and take the supremum of the prediction norms. The bound for every partition is the same.

This treats extra observations with controlled information. In particular no bound on conditional information for a second complete perpendicular family of planes has been used.

## Several directions with open gaps at the intersections

The same matrix estimate (1) holds on the following observations of the selected law. Take finite sets of coordinate levels $D_y,D_x,D_z$. Start with the $y$ planes. Add the pieces of the $x$ planes at distance at least $r>0$ from the $y$ planes. Finally add the pieces of the $z$ planes at distance at least $r$ from the $y$ and $x$ planes. Use a fixed bounded space and time window throughout, and allow width $\epsilon$ about the planes, with the indicated omissions. One can use different fixed open gaps in the different steps. The conclusion includes arbitrary joint functions of all the observed links. It also includes the extra records in (2).

We prove the assertion. An observation on a plane may include the entire relevant time interval. We enlarge the windows tangentially by fixed amounts when needed. Suppose that $B$ is the old observation with the matrix estimate and $C$ is the family being added. Choose $N$ small shifts $u_i$ normal to the new planes so the $C_i=U_{u_i}C$ have mutually separated normal projections. The old observation can be enlarged in that direction to one common $B'$ containing all the $U_{u_i}B$, still with the matrix estimate. A shift in the new direction does not change the earlier omissions.

For distinct $i,j$ the law on $(B',C_i,C_j)$ is uniformly absolutely continuous relative to the law keeping the two pair marginals $(B',C_i)$ and $(B',C_j)$ and making $C_i,C_j$ conditionally independent given $B'$. Here and below uniformity is for fixed shifts, gaps and windows, as $\epsilon$ decreases. We give the proof from the ordinary Wilson transfers.

First consider arbitrary finite partitions of the three observations, even with the number of atoms depending on the cutoff. The [sixteen-copy bound (2)](../../Working/YM4_Sharp_Row.md#control-of-close-pairs) and Hölder on the copies give, for an event $A$ of these partitions,
$$
             \mathbb P_{\rm sel}(A)\le C\,\rho(A)^{1/16}
$$
in the ordered upper limits, with $\rho$ the marginal of the unselected comparison cube on one copy. This estimate follows since every indicator in the reflected array is at most one. The argument can equally be used before the ordered limits with the selector factor there. Choose the whole bounded geometry strictly inside the comparison cell.

On this cube there is an event bound by a constant times a positive power of product probability. To see this, first separate the old $y$ strips from the complementary intervals containing all other observations, in the $y$ transfer. Use margins strictly inside the given gaps. At the step of adding $z$, in each complementary interval next separate the old $x$ strips from those containing the new readings by the $x$ transfer. In the last groups separate the new $i$ and $j$ observations by the transfer in the new normal. At the step of adding $x$ the intermediate separation in $x$ is omitted and the last transfer is already in $x$.

For details on this domination, rescale by the common volume pressure as in [the matrix-entry expansion](../10-Time-faces/YM4_Joint_Observations.md#fixed-quotients-and-free-margins). In each free gap assign a positive fixed fraction at each end for summing the corresponding indices. The product of traces of the remaining positive widths bounds the total absolute coefficients. For each occupied interval the matrix-entry measure is dominated on events $E$ by the Hilbert–Schmidt norm of its kernel with insertion $1_E$. The square of the norm is the integral of the two indicators on the doubled interval. Since both are bounded by one this gives a square root bound in terms of the marginal there. For domination on products one can in fact use the two indicators separately after splitting in the **next** direction. In that direction the reflected copies have the same normal projections. Group all occurrences with the same projection interval, including both copies, and retain a fixed free gap for the other intervals.

Here is explicit norm accounting to avoid a product assumption on a joint event. At the last separation, bound each individual interval measure by its variation with weights from the incident free powers. The sum of the product measures is dominated by a fixed product measure by summing each factor's incident indices independently, spending half of each gap at each end. Their masses are bounded by the free traces and the uniform variation bound. At a previous separation apply the Hilbert–Schmidt square to each matrix entry on its group. The descendant bound by a product of reference measures for the projected groups gives, on discarding one of the two indicators, a bound by $C(\bigotimes_k\rho_k(E))^{1/2}$, where the $\rho_k$ refer to the separate projected groups on the retained copy. More generally an exponent $\alpha$ downstairs gives exponent $\alpha/2$ here. The same argument applies to total variation by using a bounded function supported on the event. On finite partitions such an event bound gives a uniformly bounded density in every $L^q$ with $1<q<1/(1-\alpha/2)$, by integrating the distribution function of the density. Products of the densities have the same $L^q$ bound up to constants on the product reference. Summing the original coefficients preserves the bound. Intervals carrying only one final observation group can use the doubled marginal directly. Group the resulting references belonging to the same one of $B',C_i,C_j$. Thus what is used here is domination **on events by a fixed positive power** of product probability, with a uniform constant. Any of the intermediate square roots only decreases the positive exponent.

Consequently for the joint law $P$ on any finite partitions there are product references $R$ and fixed $\alpha>0,M<\infty$ such that $P(A)\le M R(A)^\alpha$. This gives $D(P\Vert R)\le C_{\alpha,M}$ by the same density bound. By the chain rule
$$
                I_P(C_i;C_j\mid B')\le D(P\Vert R).
$$
These statements pass on finite partitions to the selected law, since the reference probabilities on their labels have convergent subnets. One can then refine all partitions, or use the bound on relative entropy with respect to the product of the three actual marginals, which is at most the original bound. The latter passes by the supremum formula for relative entropy on finite partitions. Equivalently for a calculation with finitely many conditional predictions approximate each in second norm by projections using finite partitions, including the same finite partition of $B'$ in both of the pair predictions. This proves the uniform absolute continuity assertion. In this argument there is an empty interval on every branch used to separate groups. The estimate has no dependence on the size of the partitions.

For bounded $v,Hv$ put $q_i=\mathbb E[Y\mid B',C_i]$ with $Y=ZZ^*$. Under the conditionally independent law the expectation of the nonnegative quantity $\operatorname{Tr}(q_i q_j)$ is exactly
$$
                    \mathbb E\|\mathbb E[Y\mid B']\|_{\rm HS}^2.
$$
This tends to zero by the old estimate and the uniform moment bounds. Uniform absolute continuity carries convergence in probability to the actual law. The moment bounds for $Y$, conditional Jensen and Cauchy–Schwarz give uniform integrability there. Hence the actual cross terms tend to zero too. In particular
$$
 \left\|N^{-1}\sum_i q_i\right\|_2\le
                N^{-1/2}\|Y\|_2+o(1).
$$
But $\langle Y,q_i\rangle=\|q_i\|_2^2$, and by the inclusions and the spatial continuity of $Y$ these norms are at least $\|\mathbb E[Y\mid B,C]\|_2-\eta$ when the shifts are small enough. Pair the average with $Y$ and send $N$ to infinity and $\eta$ to zero. This proves the next matrix estimate, and the form approximation used for (1) finishes the proof.

The openings here are in the **conditioning** sets. No omission is required in the row function or Wilson column $v$. This calculation cannot take the opening to zero before the increment limit, since the transfer comparison of the three marginals uses it.
