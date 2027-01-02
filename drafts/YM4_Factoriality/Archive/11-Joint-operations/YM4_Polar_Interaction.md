# Independent motion of the two parts of a centred Wilson reading

We use the [two separated sharp polar groups](YM4_Polar_Histories.md) at a prescribed radius in a selected ergodic vacuum. Work first in length units $R=1$, with $L=1+\log(1/d)$. For a real joint table $A=f(X,Y)$ let $K$ be its supremum after optimal scalar subtraction, $\delta=D_A(0,d)$, and use $\gamma,C_\ell,J$ of [the adjacent-interval comparison](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides).

For each fixed $C_0$ one has the full estimate
$$
       D_A(s,d)\le C\, (d/s) D_A(0,d)\qquad(d\le s\le1)
                \quad\text{if}\qquad K^2\le C_0 L^2 J .          \tag{1}
$$
The directions of the two groups need not agree. Neither the number of labels nor the rank of the table enters. In particular $K^2\le C_0 L^2\delta$ suffices, since $\delta\le C J$. This removes the increasing coefficient in [the scalar displacement estimate (23)](YM4_Polar_Histories.md#a-sharper-error-for-two-groups) on the entire indicated class. The proof treats the component with two vanishing product marginals separately. It is important to average the two displacements **independently** before estimating its energy.

## Histories on a finite set of parallel copies

Translate one polar group along its own axis $e$, keeping every displacement in a fixed short interval. Use a table $D$ of all the sharp readings on those copies at two times of separation $d$. Write $b_D,b'_D$ for the centred columns in the two orientations, $N_D=\|D\|_{L^2(\nu)}$ for the actual history norm, and $M_D=\|D\|_\infty$. If the offsets lie on a regular grid of step $h\ge d^{1/8}$, $h\le1$, then for $0<v\le1$
$$
     \|T_v b_D\|+\|T_v b'_D\|
       \le C\sqrt{(h^{-1}+1+|\log v|)/L}\,
                          (N_D+e^{-c/\sqrt d}M_D).               \tag{2}
$$
With at most four arbitrary offsets in the same interval one can replace $h^{-1}$ by a constant, independently of their spacing.

Here are the details for the coalescing rows. Use [the history continuation and derivative estimate (2)–(5)](YM4_Polar_Histories.md#two-interleaved-observations). In its longitudinal average take dyadic $t$ in $[d^{1/3},d^{1/4}]$ and $c d^{1/8}\le r\le r_0$ with a small fixed $r_0$. At $y e$ the time clearance is at least a fixed multiple of the distance from $y$ to the set of offset differences if that distance exceeds $C_\kappa t$. Use the trivial estimate $B_t(0)\le C q_t$ inside these neighbourhoods, and integrate the second-derivative bound on dyadic bands of distances outside. The number of differences whose nearest-point cells can occur in $[-r,r]$ is at most $C(1+r/h)$ since zero is one of the differences. With four arbitrary offsets use $16$. Thus (6) of the history proof holds with this extra multiplicity. Put $\bar N=N_D+e^{-c/\sqrt d}M_D$ with $c$ sufficiently small. Summing the dyadic list gives, for either column,
$$
        \int_{0<E\le 1/r} E\,d\mu_b
                          \le C (1/r+1/h)\bar N^2/L .
$$
For four offsets use $C/r$ only. At $r=r_0$ integrate further in three spatial dimensions as in the proof of (4) there. This gives the bottom mass at most $C\bar N^2/(hL)$, or $C\bar N^2/L$ for four offsets. In that step the far-clearance bound applies outside a fixed ball containing all the copies. The band $[\lambda,2\lambda]$ up to $\lambda=d^{-1/8}$ consequently costs $C(1+1/(\lambda h))\bar N^2/L$, or $C\bar N^2/L$ for four offsets. Sum with the heat, using the total norm on the last tail for $v\ge d^{1/16}$, and the total norm alone at smaller heats. This proves (2).

We need two consequences. First, if $D_1,D_2$ are two separate history functions on disjoint subsets of at most four offsets in all, with minimum cross separation $g\ge c d^{1/8}$ along the line, then
$$
   |\operatorname{Cov}(D_1,D_2)|
     \le \frac{C(1+|\log g|)}{L}\,\bar N_1\bar N_2.               \tag{3}
$$
Use real tables for simplicity. The two groups have clearance $c_\kappa g$. On the circle of radius $c'g$ about $-id$ in the external variable of the history continuation, outside the strip $|\operatorname{Im}(t+id)|\le 2d$, use (2) on both ends with half the available heat. The integral of the logarithmic singularity divided by the circumference is at most $C(1+|\log g|)$. Inside the strip bound by $C\bar N_1\bar N_2$ as follows. The two horizontal edges cost $N_1N_2$ in the centred orders. On the short sides at real distance $2c'g$ use (3) of the history calculation with the joint supremum $M_1M_2$. Harmonic measure of those sides on the part of the circle in the strip is $O(e^{-c''g/d})$. This absorbs the exponent $C(d^{-6}+d^{-1/2})$ after division by $\bar N_1\bar N_2$. The remaining arcs have relative length $O(d/g)$. The circle mean now proves (3), since the centre is exactly the true joint reading. There is no factor depending exponentially on $1/g$.

Second, keep one group $X$ at one position and use an arithmetic grid of copies of the other group $Y$, at their fixed intergroup clearance. For any joint table $D$ of the two histories let $\pi$ be their actual law and $\mu$ the product between the $X$ history and the entire grid history of $Y$. We have for every fixed $m$
$$
     |(\pi-\mu) D|
       \le \frac{C_m}{\sqrt h\, L}\|D\|_{L^2(\mu)}
                                         + C_m L^{-m}\|D\|_\infty . \tag{4}
$$
Indeed on the outer edges in [the comparison proof (12)](YM4_Polar_Histories.md#comparison-with-the-product-of-the-two-history-laws) use the [Hilbert–Schmidt decomposition (19)](YM4_Polar_Operations.md#two-sharp-times-with-the-full-hilbert-schmidt-gain) for the single $X$ group. For each $X$ atom use (2) on the corresponding $Y$ table. Cauchy–Schwarz over the $X$ atoms gives exactly the product norm. The discarded variation on the $X$ side costs the joint supremum times $e^{C_m v^{-5}}L^{-m}$ at available end heat $v$, using the plain column bound on $Y$. The $e^{-c/\sqrt d}$ term in (2) is absorbed in the same error. Close the rhombus as there, with the same constants for the joint compact box. This is the step where using all the arithmetic offsets as a single set of labels matters.

## The average in just one argument

Assume now that $f$ has zero mean in **each variable with the other fixed**, using the single-group marginals. Write $M=\|f\|_\infty$ and $\delta_*$ for its initial drop in the product of the two separate history laws. Define
$$
     A(u,v)= f(X_{u e_X},Y_{v e_Y}) .
$$
Fix a small interval $[-b,b]$ of the two displacements so all intergroup clearances remain positive and the preceding geometry applies. Let $k_n$ be the real polynomial reproducing kernel of degree $n$ on this interval from [the proof of (DE)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#coherent-sums-of-arbitrary-products-on-separated-sites). We use $\|k_n\|_1\le C$, $\|k_n\|_\infty\le C n$. Take
$$
           n\asymp 1+\log L,\qquad N=\lceil n^{12}\rceil,
                        \qquad h=2b/N .
$$
For fixed $u$, let $F_u=\int k_n(v) A(u,v)\,dv$. Uniformly in $u$,
$$
   \delta_d(F_u)\le C\left(
     \frac nN \delta_*+
     \frac n{\sqrt N}\frac M L\sqrt{\delta_*}
                       +L^{-6} M^2\right).                     \tag{5}
$$
The same estimate holds after interchanging the two arguments.

To prove it take the $N$ grid points of spacing $h$ with a common offset in $[0,h]$ from the left endpoints of the subintervals. Put $a_j=h k_n(v_j)$. Then $\max |a_j|\le C n/N$ and $\sum |a_j|\le C$ by the pointwise decay $C n(1+n|v|/b)^{-4}$ with constants for the fixed $b$. The desired integral is the average of these sums over the common offset. The drop is a nonnegative quadratic form, so it suffices to prove (5) for the grid sum. One may use fixed finite partitions first and take the spatial integrals by strong continuity.

In the product law condition on the two $X$ outcomes $\alpha=(x,x')$. Write
$$
       g_j=f(x,Y_{v_j,0})-f(x',Y_{v_j,d}),\qquad
       m_\alpha=\mathbb E_Y g_j^2 .
$$
The $g_j$ have mean zero, identical second moments, and $|g_j|\le 2M$. Also $\int m_\alpha\,d\pi_X=2\delta_*$. By (3), for all distinct positions the absolute pair expectations are bounded by
$$
                 C\frac{1+\log N}{L}m_\alpha
                                             +C e^{-c'/\sqrt d}M^2 .
$$
For the fourth moment expand the four sums. Whenever an index occurs just once, separate its centred factor from the other three by (3). The second norm of the other product is at most $4M^2\sqrt{m_\alpha}$, even when some indices coincide. The remaining index patterns have two pairs or all four equal, so the sum of absolute coefficients is at most $C(\sum |a_j|^2)^2$. As $(1+\log N)/L\le C(n/N)^2$ for the chosen $N$, these estimates give, with $Z=\sum a_jg_j$,
$$
 \begin{split}
      \mathbb E_\mu Z^2 &\le C(n/N)\delta_*+ C e^{-c'/\sqrt d} M^2,\\
      \mathbb E_\mu Z^4 &\le C(n/N)^2 M^2\delta_*+
                                                     C e^{-c'/\sqrt d} M^4 .
 \end{split}
$$
Apply (4) to $Z^2$ with $m$ sufficiently large. The second line absorbs the loss $\sqrt N$ in (4) and proves (5). All laws here use the original two times, including the shared grid offset. There has been no reversal of just one collection of observations.

## The two displacements together

Let $z(u,v)=m_d(H)^{1/2}A(u,v)1$, with the initial energy multiplier of (AM). Use real scalar products. There is a constant $c_1$ such that
$$
       (z(u,v),z(u',v'))=0
              \quad\text{if}\quad |u-u'|>c_1 d
                             \ \text{and}\ |v-v'|>c_1 d .        \tag{6}
$$
This uses commutation of all four cross pairs with the two small time margins in $m_d$. We do not assert vanishing when just one of the two differences is large. Also
$$
           \sup_{u,v}\|z(u,v)\|^2\le C(\delta_*+M^2/L^2).         \tag{7}
$$
Apply (4) with a single position in each group, or (12) of the history estimate, to the square of the initial change. Its product second norm costs at most $C M\sqrt{\delta_*}$.

Set $Z_n=\int k_n(u)k_n(v) z(u,v)\,du\,dv$. In the squared norm insert the indicator identity
$$
       1_{\text{at least one close pair}}
          =1_{\{|u-u'|\le c_1d\}}+1_{\{|v-v'|\le c_1d\}}
              -1_{\{|u-u'|\le c_1d,\ |v-v'|\le c_1d\}} .
$$
This is permitted by (6). In the first term integrate **both** $v,v'$ before taking absolute values. The integrand is now the real pairing of the averaged columns of (5) with the energy multiplier. Use Cauchy–Schwarz and $\int\int |k_n(u)k_n(u')|1_{\{|u-u'|\le c_1d\}}\le C d n$. Do the same in the other direction. On the intersection use (7). Therefore
$$
    \|Z_n\|^2\le C dn\left(
         \frac nN\delta_*+\frac n{\sqrt N}\frac M L\sqrt{\delta_*}
                   + L^{-6}M^2\right)
             +C (dn)^2(\delta_*+M^2/L^2).                        \tag{8}
$$
There is no expansion of the joint function into a sum of separate terms in this estimate.

For $\lambda_0=1+\log L$ and $Q=1_{[0,\lambda_0]}(H)$,
$$
              \|Q z(0,0)-Q Z_n\|^2
                       \le C d\lambda_0 e^{2\lambda_0}2^{-2n} M^2 .
                                                                    \tag{9}
$$
Indeed the separate spatial displacement of either group gives a holomorphic vector $T_1 A(u,v)1$ of norm at most $C M$ in a fixed disc in that parameter with the other parameter real. In [the vector proof (21)](YM4_Polar_Histories.md#continuing-the-heated-joint-column) simply use zero spatial velocity on the other group, keeping the time velocities $6j$. The proof uses the upper bound two on spatial velocity differences, unchanged by this choice. Use the same small fixed $b$ inside half each disc. Applying $Q m_d(H)^{1/2} T_1^{-1}$ costs at most $C\sqrt{d\lambda_0}\,e^{\lambda_0}$, where the product is bounded. Taylor reproduction first in one variable with the other fixed and then in the second uses only the bounded first norms of the two kernels. This proves (9).

It follows that for every sequence of these doubly centred tables with
$$
                            M=O(L),\qquad \delta_*=O(1)
$$
one has
$$
     \frac{1}{d}\left\|1_{[0,1+\log L]}(H)
                          m_d(H)^{1/2} A(0,0)1\right\|^2\to0.   \tag{10}
$$
Take $n$ the ceiling of a sufficiently large constant times $1+\log L$ in (8) and (9). In particular the factor $n^2/\sqrt N$ vanishes. This conclusion requires neither a vanishing product drop nor a bound on the original second norm independent of $L$.

## Finishing (1)

Suppose there is a sequence with unbounded comparison ratios. By (B) of the adjacent-interval comparison, $D_A(s,d)\le C(d/s)J$ and $\gamma\le\delta$. Thus after division by $\sqrt J$ the sequence has $J=1$, $\delta\to0$, $\gamma\to0$, $K\le C\! L$, and $d\to0$. There is a dyadic $\ell$ at which $C_\ell=1$. By the [two-group bound (23)](YM4_Polar_Histories.md#a-sharper-error-for-two-groups),
$$
       1\le(\ell/d)D_A(\ell,d)\le
           C\{\delta+\ell\delta\log(2L)+\ell(K/L)\sqrt\delta\}.
$$
Hence $\ell(1+\log L)\to\infty$. The bound (23) at zero displacement on the product drop also gives $\delta_*\le C(\delta+K^2/L^2)=O(1)$.

Use a scalar subtraction keeping the table bounded by $K$. In the product of the single-row marginals split the function into its constant, its two centred marginals and its part with both marginals zero. The product drops of these three nonconstant parts add. This follows either from the product conditional expectations or by integrating the two-time products, since each vanishing marginal kills all the corresponding mixed terms. By the [conditional bad-event estimate (14) and marginal argument (16)](YM4_Polar_Histories.md#the-conditional-probability-that-matters), the **true one-group** drops of the two marginals tend to zero. In this case no clipping is required, since $K=O(L)$ already. By (AM) their $C_r$ tend to zero uniformly over $d\le r\le1$.

The remaining interaction has supremum at most $4K$, product drop at most $\delta_*$ and true initial drop tending to zero by the triangle inequality for the square root of the drop. Its $J$ stays bounded by the analogous triangle inequality for the maximum of the finite-interval norms. Apply (10) to this part. On $E\le1+\log L$ the multiplier of $C_\ell$ is at most $C\ell E\le C m_d(E)/d$, so the contribution tends to zero. Above $1+\log L$ use the bounded mass on every dyadic band and the bound on the whole tail above $1/d$ from the bounded $J$. The sum with the multiplier $e^{-2\ell E}(1-e^{-\ell E})^2$ tends to zero since $\ell(1+\log L)\to\infty$. The triangle inequality with the two marginals contradicts $C_\ell=1$.

All these arguments can first be made on finite partitions at each prescribed $d$. For a general bounded sharp joint reading approximate in the true and product row laws simultaneously by bounded simple rectangular functions with the same supremum bound. For example use the conditional averages for their sum measure. The initial norms and every heat difference converge, uniformly in the choice of heat for the errors by contraction. On a normalised sequence choose the errors tending to zero. A bound on the product essential supremum is also a bound in the true law by the faithful normal product of the separated sharp algebras. This completes the proof of (1).
