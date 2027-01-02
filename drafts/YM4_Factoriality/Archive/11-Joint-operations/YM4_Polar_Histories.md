# Two groups of sharp Wilson measurements with different polar axes

Use a fixed selected ergodic vacuum, a prescribed $R$, and length units $R=1$. All constants may depend on the original units. Use [genuine sharp measurements](../02-Reconstruction/YM4_Sharp_Multiplication.md) in a fixed compact link box, with the joint probability and time embeddings of [the common remote face (26)–(27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). A polar group has all its physical assignments in
$$
   \{(t,x):\ ||x|-1|+|t|<c_*d,\quad |x\cdot e|>\kappa\}
$$
with $c_*,\kappa>0$ fixed. We allow arbitrary finite partitions by such measurements and their probability limits. The two groups may have different directions $e$. Assume a fixed positive spatial distance between their assignments for small $d$. No bound on the number of outcomes or on the size of a joint function is imposed.

Here is the conclusion at fixed positive heat. For real joint row functions $w$ write $a=(w-\mathbb E w)1$, and use $\gamma,C_r,J$ of [the adjacent interval comparison (A)](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides) with the same $d$. Along any sequence with $d\to0$,
$$
       J\le 1,\qquad \gamma\to0
        \quad\Longrightarrow\quad
              \|T_s a\|\longrightarrow0\quad(s>0\ \text{fixed}). \tag{1}
$$
In particular a violation of (A) on this class after division by $\sqrt J$ cannot have a maximising dyadic length bounded away from zero. The proof below uses the actual joint laws of the two groups at two times. We do not assume independence, a uniform lower bound on their density, or an expansion of the row with bounded coefficient norm.

## Two interleaved observations

For a single group take two sharp partitions $P_i,Q_j$ at the reference time. The second will be read after a time $d$. Put $U(z)=e^{izH}$ and
$$
     W_D(z)=\sum_{ij}D_{ij}P_i U(dz)Q_j,\qquad W_D=W_D(i).
$$
The conjugate reverse table uses the reversed partitions and conjugate transposed coefficients, so its value at $i$ is $W_D^*$. The two columns $W_D1,W_D^*1$ have norms at most $N=\|D\|_{L^2(\nu)}$ on the true two-time law, by conditioning on the two ends. Their centred versions are denoted $b,b'$. Write $K=\|D\|_\infty$, $L=1+\log(1/d)$. For the moment every table is finite. Fixed meshes and finite partitions precede the limits defining the law. The joint probability statements follow by the bounded sharp approximations and the ordered kernel identity [in (2)](../08-Currents-and-forces/YM4_Local_Current.md#the-time-order-including-collapsing-gaps). General positive gaps can also be reached by continuity of the finite sharp columns.

Take two such words $W_1,W_2$ whose separate entries commute across the two groups for real time shifts of modulus less than $g$. Include spatial translates in their definitions if desired. Consider
$$
          F(z,t)=\omega(W_1(z)U(t)W_2(z)).
$$
For $|dz|,|t|\le c g$, $\operatorname{Im} z\ge0$, it has a continuation in $t$, with
$$
       F(z,t)=\omega(W_2(z)U(-t-2dz)W_1(z))                     \tag{2}
$$
where the right side uses the continuation from its own upper external half-plane. At $z=i,t=-id$ this is the probability pairing of the two readings **at the same two times**. Both statements extend linearly to a single arbitrary table on the two histories.

For clarity, for real $z,t$ sufficiently small in the indicated units, commute the four entries into the opposite group order, keeping the order within each group. The first time of the second group was $dz+t$ and the last was $2dz+t$, giving the shift in (2). At real $z$ this glues the two orders through a real $t$ interval. The proof of [the continuation (13)–(14)](../08-Currents-and-forces/YM4_Local_Current.md#analyticity-across-a-whole-euclidean-word) applies with the sum $\Gamma$ of the absolute coefficients as an initial bound. In detail, for the $p$th external derivative use $C^{p+1}p!\Gamma g^{-p}$ in a smaller glued disc for real $|dz|<g/8$, and $C^{p+1}p!\Gamma v^{-p}$ everywhere at $t=iv$, $0<v<g/8$. Interpolation in the upper $z$ half-plane gives the first bound times $(g/v)^{p/4}$ for $|dz|\le c g$. Taylor integration with $p=2k+2$ gives $C^{k+1} k!\Gamma g^{-k}$ for the $k$th derivative down to $v=0$. The Taylor series gives a common disc. Boundary uniqueness in $z$ gives (2). For the probability assertion restrict to $t=-dz$. On the real $z$ diameter the two first entries coincide in time and so do the two last entries. Their joint products have the single gap $dz$. Boundary uniqueness on this line gives the assertion at $i$. This avoids interchanging adjacent insertions at complex times.

We record a bound independent of $\Gamma$. If $d\le c g$, $d\le1$, for any joint coefficient table of supremum $K_0$ and $k=0,2$,
$$
  |\partial_t^k F(i,r-i\alpha d)|\le
            g^{-k}e^{C d^{-6}} K_0 ,
   \qquad |r|\le c_1 g,\quad -1\le\alpha\le3 .                   \tag{3}
$$
Use the rhombus $|\operatorname{Im}w|\le\eta(1-|\operatorname{Re}w|)$, $z=i(1-w^2)$ and $t=r+\lambda g w-\alpha d z$. Fix small $\lambda,\eta$ in that order, then decrease $c,c_1$. For $\rho=1-|\operatorname{Re}w|$, the internal heats on the edges are at least $d\rho$. The external heat on an upper edge, or the reversed external heat on a lower edge, is at least $c_2 g\rho$. Reserve a third of it on each outside word. By [the two sums (10)](../10-Time-faces/YM4_Separated_Rows.md#the-estimate-on-arbitrary-incoming-vectors),
$$
     \sum_{ij}\|T_{c_2 g\rho/3} P_i U(dz)Q_j1\|
                                \le e^{C(d\rho)^{-6}} .
$$
Apply the incoming-vector bound first to the sum over $i$ and then to the sum over $j$, retaining at most one unit of each heat. The same holds in reverse. The remaining external heat costs $C(g\rho)^{-k}$ for the derivative. Multiply by $\exp(-C'd^{-6}(1-w^2)^{-6})$. For small $\eta$ its decay absorbs both losses. The continuation for each finite table is bounded at the two tips before multiplication. The maximum principle gives (3), also for arbitrarily large $g$ if each group separately fits a translate of a fixed box.

## Logarithmic decay for one group at two times

For every fixed $m$ and $K\le L^m N$, both centred columns $u=b,b'$ obey, for $d$ sufficiently small,
$$
  \mu_u((0,1])+
   \sup_{1\le\lambda\le d^{-1/8}}
                  \mu_u([\lambda,2\lambda])\le C N^2/L .         \tag{4}
$$
Here $\mu_u$ is the energy measure. The same proof works for a single row with no size restriction, since its external correlation uses no internal gap or bound (3). We give the argument with the internal gap.

Write
$$
 B_t(y)=\operatorname{Re}\sum_{u=b,b'}
     \langle u,(T_t-T_{2t})U_y u\rangle,\qquad
 q_g=\sum_{u=b,b'}\left\langle u,\frac{gH}{1+g^2H^2}u\right\rangle .
$$
When the two groups are this group and its translate by $y$, with commutation margin $g\ge\sqrt d$, one has for $0<t<c_3g$
$$
        |B_t(y)|\le C t(t+d) g^{-2}
                 \left(q_g+e^{-c_4 g/d}K^2\right).               \tag{5}
$$
Indeed take the conjugate reverse as the first word and the translated original as the second. Use also the instance with the two roles of the original and its conjugate reverse exchanged. The real part of the sum on the imaginary external line is even around external length $-d$ by (2), since reversing the spatial displacement conjugates the autocorrelation on the positive length ray. Subtracting vacuum constants has no effect on derivatives.

At external heat $v>0$, in either order, the second derivative costs
$$
     C g^{-2}(g/v)^3 q_g\qquad(0<v\le g).
$$
This follows by bounding $E^2 e^{-vE}(1+g^2 E^2)/(gE)$ and Cauchy–Schwarz. Use these bounds on the horizontal edges $\operatorname{Im} t=d,-3d$ of the rectangle in (3), and (3) on the short vertical edges. For $|\operatorname{Re}t|\le c_1g/2$ their harmonic measure is at most $C e^{-c_5g/d}$, by the hyperbolic cosine majorant of [the rectangle estimate (18)](../08-Currents-and-forces/YM4_Local_Current.md#arbitrary-functions-of-the-observed-labels) with the width changed by a constant. Interpolate logarithms using $q_g+e^{-c_4g/d}K^2$ on the long edges in place of $q_g$. The extra exponent is bounded by $C e^{-c_5g/d}(d^{-6}+g/d)$, uniformly bounded for $g\ge\sqrt d$. Thus the interior bound is $C g^{-2}(g/d)^3(q_g+e^{-c_4g/d}K^2)$. On the circle of radius $r_*=c_1g/4$ multiply the derivative by $(1-t^2/r_*^2)^3$. On the circle this has modulus $(2|\operatorname{Im} t|/r_*)^3$. It removes the last loss both inside the rectangle and outside, where the original or reversed spectral estimate applies directly. The maximum principle gives the desired second derivative bound in the half disc. Integrating from the symmetry point and then over $[t,2t]$ proves (5).

Take a smooth symmetric probability average $K_r$ of translations along $e$, supported on $[-r/2,r/2]$ with a fixed rescaled density. For $r\le r_0(\kappa)$ and $C_\kappa d\le|y|\le r$ along this line, the clearance is at least $c_\kappa |y|$ by [the geometric inequality (AM)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#joint-observables-on-both-polar-regions). Use dyadic $t$ in $[d^{1/3},d^{1/4}]$, a list of length comparable to $L$. For $d^{1/8}r_0/4\le r\le r_0$ and sufficiently small $d$,
$$
 \frac r t\sum_u\langle K_r u,(T_t-T_{2t})K_r u\rangle
  \le C_\kappa\left(q_t+\sum_{k\ge0}2^{-k}q_{2^k t}
                                      +e^{-c/\sqrt d} K^2\right). \tag{6}
$$
In the average of the displacement use $|B_t(y)|\le B_t(0)\le C q_t$ out to $C_\kappa t$. Thereafter use (5) on successive dyadic intervals, choosing $g$ proportional to their lower endpoints. Changing a scale in $q$ by a fixed factor changes the bound by a fixed factor. The displacement density is bounded by $C/r$, giving (6).

Over any dyadic grid the sum of $q_t$ is bounded by $C N^2$, by summing the scalar multiplier. For $0<E\le 1/r$ the multiplier of $(T_t-T_{2t})/t$ is at least $c E$ and the spatial average has Fourier modulus at least $\cos(1/2)$ by the forward cone. Sum (6) to get
$$
             \int_{0<E\le 1/r} E\,d\mu_u\le C N^2/(rL).
$$
This proves the band part of (4). To sum down to zero take $r=r_0$ and one $t$ where the left side of (6) is at most $C N^2/L$. Average $K_r u$ further by a three-dimensional probability density supported in the ball of radius $1/(2\lambda)$ for $0<\lambda\le1$. Its displacement density is bounded by $C\lambda^3$. On $|y|\le6$ bound the correlation by its value at zero for $K_r u$. Beyond this use (5) before the longitudinal averages, with clearance proportional to $|y|$, and $q_g\le C N^2$. Integrating $|y|^{-2}$ gives
$$
      \int_{0<E\le\lambda} E\,d\mu_u
          \le C N^2\big(\lambda^3/L+t\lambda^2\big).
$$
Divide by the lower energy on successive dyadic bands. Since $t\le d^{1/4}$ and the centred columns have no stationary component, this proves (4).

## Summing the singular values and controlling rare outcomes

For $s>0$ write $A_s D=T_s b$, and use the same notation for the reverse map on conjugate coefficients. For each fixed $n$ and $(\log L)^{-1/5}\le s\le1$, each map has a decomposition
$$
       A_s=B_s+E_s,\qquad
       \|B_s\|_{\mathcal S_4(L^2(\nu),\mathcal H)}
                  \le e^{C_n s^{-5}}/\sqrt L,\qquad
       \sum_\alpha\|E_s1_\alpha\|\le L^{-n}.                      \tag{7}
$$
Here $\alpha$ is a whole two-time outcome. Moreover if $F$ is a set of outcomes of probability $o(1/L)$, then for each fixed $s$
$$
                \sqrt L\,\|B_s 1_F\|_{\mathcal S_4}\to0 ,         \tag{8}
$$
where $1_F$ on the right of a map denotes restriction of its input. This gain on rare sets will be needed even though the original functions need only be bounded separately at each $d$.

First consider any $q$ orthonormal vectors $v_j$ and let $u_j=V_0 T_s v_j$, $u'_j=V_h T_s v_j$. For the compact observations $\mathcal G$ in a window $[0,h]$ with $0<h<s/4$, one has
$$
       \sum_{j=1}^q\|\mathbb E[u_j\mid\mathcal G]\|_2^2
                              \le C e^{C s^{-5}}+C q h/s .        \tag{9}
$$
Indeed for the two random vectors $u,u'$ of length $q$, the matrix $M=\mathbb E[u(u')^*\mid\mathcal G]$ satisfies $\mathbb E\|M\|_{\rm op}\le e^{C s^{-5}}$. On each finite partition this follows from [the sum of operator norms (27)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors) on the entire interval. The matrix integrals are compressions or transposes of the sandwiches there, by conditioning at both ends. Approximate the entries in first norm to pass to the sigma field. Take a measurable unit direction $c$ along the conditional vector $\mathbb E[u\mid\mathcal G]$, arbitrary at its zeros. Then
$$
 \mathbb E|c^*u|^2\le \mathbb E\|M\|_{\rm op}
                  +(\mathbb E|c^*u|^2)^{1/2}
                       (\mathbb E\|u-u'\|^2)^{1/2}.
$$
The last squared difference is at most $C q h/s$ by the heat spectrum. Conditional Jensen proves (9).

For a centred table with $\|D\|_2\le1$, $\|D\|_\infty\le L^m$, let $Y_h$ be $\sqrt L$ times the ordinary time average of its translates with first time in $[0,h-d]$. We use $h\le1/4$ and $h$ bounded below by any fixed inverse power of $L$. Then
$$
     \|Y_h\|_2^2\le C(1+\log(1/h)),\qquad
     \left|\sqrt L\langle v,T_s b\rangle-
              \mathbb E[\overline{V_0 T_s v}\,Y_h]\right|
                            \le C h s^{-2}\|v\| .                 \tag{10}
$$
The same bounds apply to the centred version of a table with these bounds before centring, by using (4) on the original table. For the first inequality, overlapping intervals in the square cost at most $C Ld/h$. For disjoint intervals with intervening time $t$ the covariance is bounded by the average of the two quadratic forms of $T_t$ on $b,b'$, by the ordered kernel identity and Cauchy–Schwarz. Integration gives a bound by $C L$ times the integral of $\min(1,1/(hE))$ on the two measures. Use (4) up to $d^{-1/8}$, then the total norm. For the second bound use the average of $\langle v,T_{s+r} b\rangle$ and $\sqrt L\|H T_s b\|\le C s^{-2}$ by (4), for $s$ in (7). All averages can be taken by Riemann sums since each finite table of bounded sharp variables is continuous in second norm under translation. If a table has norm much smaller than one, apply the proof of (4) with majorants $N=1,K=L^m$. This is all that is required in (10).

For fixed $s$ and tables supported on sets of probability $o(1/L)$ the second expression in (10) gives
$$
                       \sqrt L\|T_s b\|\to0                     \tag{11}
$$
uniformly under the same two size bounds. Indeed the first norm of $Y_h$ tends to zero by Cauchy–Schwarz on the support, including the centring term. Truncate $\mathbb E[V_0 T_s v\mid\mathcal G]$ at a fixed height and use the first norm for that part. For the rest use the second norm in (10). On the event of exceeding height $k$ the squared second norm of the prediction is bounded by
$$
              o_{k\to\infty}(1)+C\sqrt{h/s}
$$
uniformly in unit vectors and windows with $h<s/4$. This follows by replacing the row square by the two end rows and applying norm compactness to the event of probability at most $1/k^2$, exactly as in [the compact window estimate (13)–(14)](YM4_Sharp_Slices.md#uniform-convergence-of-predictions-as-the-observation-window-shrinks). Equivalently use a fixed larger window, padding both end heats to keep the same expected product. First send $d$ to zero at fixed $h,k$, then $k$ to infinity and $h$ to zero. The factor $\sqrt{1+\log(1/h)}$ is harmless.

We now prove (7). By [the finite-rank estimate (29)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors) there is an orthogonal range projection $P$ of rank at most $L^{C_n}$ such that
$$
                \sum_\alpha\|(1-P)A_s1_\alpha\|\le L^{-n}/2 .
$$
In fact choose the retained energy $E=C'_n s^{-1}\log L$. The rank is at most $\exp(C E^{5/6})\le L^{C_n}$ in the indicated $s$ range. Include the vacuum if necessary. For the sum use the differences of successive dyadic approximations from $E$ onwards, multiplying the norm of each difference by its rank as in the proof of (27). The exponent is at most $C E^{5/6}-c s E$ at the first step and decreases geometrically in the energy after increasing $C'_n$. Projection off the first range cannot increase the individual errors.

Let $p_\alpha$ be the outcome probabilities. Write $g_\alpha=P A_s1_\alpha/p_\alpha$, omitting zero probabilities. Since $\|A_s\|_{L^2\to\mathcal H}\le1$,
$\sum p_\alpha\|g_\alpha\|^2\le\operatorname{rank} P$. Discard the atoms with $\|g_\alpha\|>L^{m_0}$, taking $m_0$ large in terms of $n$ and the rank exponent. Their variation is at most $L^{-n}/2$. The remaining map is $B_s$.

Consider also its restriction to any set of atoms. For each singular value $\sigma_j\ge L^{-m_1}$, the corresponding unit right singular vector has supremum at most $L^{m_0+m_1}$ by the formula with $g_\alpha$, and vanishes outside the restriction. Choose $m_1$ greater than the rank exponent plus two. Use (10) for the first $q$ such vectors with the corresponding left singular vectors in the range of $P$, taking $h=s^2/(8q^2)$. Use (9) on the same window for all $q$ terms. This yields
$$
      L\sum_{j\le q}\sigma_j^2
                  \le C e^{C s^{-5}}(1+\log(q/s)).
$$
Consequently $L^2\sigma_q^4\le e^{C s^{-5}}(1+\log q)^2/q^2$, a summable bound. The smaller singular values cost $o(1)$ after multiplication of their fourth powers by $L^2$, by the rank bound. This proves (7). On a set as in (8) each fixed normalised singular value tends to zero by (11), and summation proves (8). In particular the argument never pays a rank factor multiplying $1/\sqrt L$.

## Comparison with the product of the two history laws

Let $\pi$ denote the actual law on $\alpha=(X_0,X_d)$ and $\beta=(Y_0,Y_d)$, the two polar groups. Write $\mu=\pi_X\otimes\pi_Y$ for the product of the **history marginals**, with their original time correlations. For every table $D$ and fixed $n$,
$$
      |(\pi-\mu)D|
                \le (C_n/L)\|D\|_{L^2(\mu)}+C_n L^{-n}\|D\|_\infty .
                                                                    \tag{12}
$$
If $D$ is supported on $F\times\{\text{all}\}$ with $\pi_X(F)=o(1/L)$, the coefficient $C_n/L$ can be replaced by $o(1/L)$. Either group can be used for this restriction. These assertions also hold for single rows by ignoring the second time.

To see this subtract the product of the two means in (2) at $z=i$ and use the external complex variable $t$. On $\operatorname{Im}t=v>0$, the covariance matrix has entries given by the inner products of the two centred columns heated by $s=v/2$, with an intervening real unitary. Use (7) on the two ends. The product of their fourth Schatten norms bounds the Hilbert–Schmidt norm of this matrix in the two probability coordinates. Explicitly the normalised entries are the covariances divided by $\sqrt{p_\alpha p_\beta}$. Thus pairing with $D$ costs $e^{C_n s^{-5}}\|D\|_{L^2(\mu)}/L$. The terms with an error in (7) cost at most $e^{C_n s^{-5}}L^{-n}\|D\|_\infty$ by variation, using (27) for the other end and the vacuum subtraction. On the indicated rare support the first coefficient times $L$ tends to zero for each fixed $s$, by (8). The same bounds hold in the reversed order for $v=-\operatorname{Im}t-2d>0$. If $0<s<(\log L)^{-1/5}$ use (27) on both whole words, bounded by $e^{C'_n s^{-5}} L^{-n}\|D\|_\infty$ after increasing the constant.

Use now $t=-id+r w$ with a sufficiently small fixed $r$ relative to the intergroup gap, and the thin rhombus in (3). On the edges with $r|\operatorname{Im}w|\ge2d$, the heat $s$ just used is bounded below by a fixed multiple of $\rho$. On the rest use (3) with $k=0$. Multiply by $\exp(-C'(1-w^2)^{-7})$. Its decay absorbs all the exponential constants, with room for a factor $L^{-n}$ on the edge portions with $\rho=O(d)$. The maximum principle and (2) give (12). For the rare support use the boundary bound at the centre integrated against harmonic measure. After the same multiplication the first coefficients times $L$ are dominated by a constant and tend to zero at every point off the tips. Dominated convergence gives the little-oh assertion. Uniformity on any sequence of finite tables follows by this argument, with zero probabilities omitted throughout.

A related estimate will detect the positive-time column. For an exterior bounded $B$ commuting with both groups throughout a fixed interval of real time shifts, put $P_i^0=P_i-p_i1$, $Q_j^0=Q_j-q_j1$ for the centred **single-row** projections of the two groups. Write $\mu_0$ for their product marginal. Then
$$
 \left|\sum_{ij} f_{ij}\,\omega(P_i^0 B Q_j^0)\right|
       \le C_n\|B\|\left(L^{-1}\|f\|_{L^2(\mu_0)}
                                    + L^{-n}\|f\|_\infty\right).  \tag{13}
$$
Use $\omega(P_i^0 U(t)B U(t)Q_j^0)$ in the upper half-plane and the reverse order with $-t$ below. For small real $t$ all three entries commute at their indicated placements. The common continuation is therefore immediate. Use (7) at the two ends with $s=|\operatorname{Im}t|$, and the same rhombus centred at zero. The middle factor costs just its operator norm. No physical assignment of a two-time joint table is used in (12) or (13).

## The conditional probability that matters

Take $\mathcal D=\{d\pi/d\mu<1/2\}$ on the finite history space. Equations (12) and its rare-support version imply
$$
       \mu(\mathcal D)\le C/L^2,\qquad
       \int \mu(\mathcal D\mid\alpha)^2\,d\pi_X(\alpha)=o(L^{-2}),
                                                                    \tag{14}
$$
and the same with $\beta$. For the first bound use $D=1_\mathcal D$ and $n=6$. For the second let $F=\{\mu(\mathcal D\mid\alpha)>\epsilon\}$ for fixed $\epsilon>0$. Its marginal probability is $O_\epsilon(L^{-2})$. Apply the rare-support estimate to the indicator of $\mathcal D\cap(F\times\{\text{all}\})$. Its product probability is $o(L^{-2})$. On the complement of $F$ bound the square by $\epsilon$ times the first power and then let $\epsilon$ tend to zero. This is stronger for the application than a total variation estimate on the joint law.

We prove (1). Centre $w$ in the true row law. By [the band bound (B)](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides) and the tail bound there,
$$
          \mathbb E_\pi |w|^2\le C L,\qquad
     \tfrac12\mathbb E_\pi|w(X_0,Y_0)-w(X_d,Y_d)|^2
                       =\delta_d(w)\le C\sqrt{\gamma}\to0 .       \tag{15}
$$
The low-band argument uses only a common bounded cone for the spatial support. Choose $k_d\to\infty$ so slowly that $k_d\le L^{1/4}$ and both little-oh quantities in (14) multiplied by $k_d^2 L^2$ tend to zero. Clip $w$ symmetrically at $k_d L$, writing $f$ for the result. Its true first-norm error is at most $C/k_d$, and its true drop is at most (15) since clipping is nonexpansive. It has
$$
                      \|f\|_{L^2(\mu_0)}^2\le C L .
$$
Indeed on $\mathcal D^c$ compare to twice its actual second moment and on $\mathcal D$ use the first bound of (14) and the clip. Here $f$ is read at the first time.

Put $f_X(x)=\int f(x,y)\,d\pi_{Y,0}(y)$ and define $f_Y$ in the other direction. In the product law the conditional mean given $\alpha$ of the difference
$Z=f(X_0,Y_0)-f(X_d,Y_d)$ is exactly $f_X(X_0)-f_X(X_d)$. On $\mathcal D^c$ the squared norm of this conditional contribution is bounded by $2\mathbb E_\pi |Z|^2$ by Jensen. On $\mathcal D$ it is at most
$$
                    4 k_d^2 L^2\int \mu(\mathcal D\mid\alpha)^2
                                                   \,d\pi_X=o(1).
$$
Consequently
$$
                         \delta_d(f_X)+\delta_d(f_Y)\to0 .        \tag{16}
$$
This argument uses neither small product drop of $f$ itself nor a lower bound on all the transition probabilities.

By (AM) each centred one-group column in (16) tends to zero in the norm $\|(1+H)^{-1}\cdot\|$. Indeed (AM) bounds all its $C_r$ by $C\delta_d$ and $\gamma\le\delta_d$. Apply (B) for the low mass, then sum the higher bands with the weight $(1+E)^{-2}$. A fixed enlargement $c_*$ of the width costs only a fixed constant in (AM), by comparison of the two scalar drop multipliers.

Let $B$ be centred, bounded, time smooth and supported in any fixed bounded exterior cone with spare clearance. Expanding both single-row projections around their means gives
$$
         \omega(B f)=\omega(B f_X)+\omega(B f_Y)
                                      +\sum_{ij} f_{ij}\omega(P_i^0 B Q_j^0).
$$
The first two terms vanish in the limit by (16) and the graph norm of $B^*1$. The last vanishes by (13) and the product second norm bound. Since $B$ commutes with the joint row,
$|\omega(B(w-f))|\le\|B\|\mathbb E_\pi |w-f|=o(1)$. Thus the original centred columns pair to zero against this entire class.

Finally $(1+H)^{-1}a$ is precompact by [compactness under the finite-interval normalisation (16)](YM4_Sharp_Slices.md#compactness-under-the-finite-interval-normalisation) at every fixed heat and the uniform dyadic tail with the inverse weight. For example insert $T_\epsilon$ first and remove it uniformly by cutting at a fixed energy and then sending $\epsilon$ to zero. The smooth exterior columns and the vacuum span a graph core for $H$. Indeed apply the preceding estimates separately to each fixed bounded cone in a distant exterior wedge. Start with the dense span of the bounded local columns in a strictly smaller translated wedge by [wedge cyclicity](../../../FACTORIALITY_4D.md#L183), smooth by a fixed compactly supported time density in the spare margin, and then use approximate identities on the domain. Hence every cluster point of the weighted columns is zero. The bounded multiplier $(1+H)T_s$ proves (1). All statements for bounded measurable joint row functions follow by ordinary second-norm approximation by finite partitions separately at each $d$, with error tending to zero before normalisation or chosen after normalisation. No uniform rate for the microscopic approximation is used.

## Any fixed finite number of separated groups

Conclusion (1) holds for joint sharp readings of any fixed number $m$ of polar groups at fixed positive mutual clearances, with an independent choice of direction for each. There is a distinction from (12). Only **two** groups at a time need second-norm estimates in the true probabilities. For every other group it suffices to have a finite measure uniformly absolutely continuous in its marginal law. This permits an arbitrary number of intervening measurements without asserting a square-integrable density for the complete joint law.

Write $\pi$ for the actual law of all two-time histories, $\mu=\bigotimes_j\pi_j$ for the product of their separate marginals, and $\alpha_j$ for their outcomes. When expanding the joint probability, centre group $j$ by replacing $W_{\alpha_j}(z)$ by
$$
               W_{\alpha_j}(z)-p_{\alpha_j} U(dz),
                   \qquad p_{\alpha_j}=\pi_j(\alpha_j).
$$
The subtracted term is an identity reading across the same time gap. The product term is $\mu$, the terms with only one centred group vanish, and each remaining term is indexed by the subset $I$ of at least two centred groups. Groups outside $I$ are integrated separately in $\pi_j$. Within $I$ choose any two groups $a,b$ as first and last.

Here is the estimate on such a term $\Lambda_I$. It applies as well to a single-row expansion with an extra bounded exterior operator $B$ of norm at most one commuting with all groups over a fixed time interval. In this latter case place $B$ between the two ends and use zero internal durations. Write $z'$ for all indices except $\alpha_a,\alpha_b$. There are positive measures $\eta$ on $z'$ with uniformly bounded masses and uniformly absolutely continuous with respect to $\mu_{z'}=\bigotimes_{j\ne a,b}\pi_j$ such that
$$
 \begin{split}
    |\Lambda_I(D)|\le{}&
      \frac{C_n}{L}\int
              \|D(\cdot,\cdot,z')\|_{L^2(\pi_a\otimes\pi_b)}
                                                    \,d\eta(z')\\
        &+ C_n L^{-n}\|D\|_\infty .                              \tag{17}
 \end{split}
$$
For tables supported on $\{\alpha_a\in F\}$ with $\pi_a(F)=o(1/L)$ the first term may also be bounded by
$$
       \frac{o(1)}{L}\sup_{z'}
                  \|D(\cdot,\cdot,z')\|_{L^2(\pi_a\otimes\pi_b)} . \tag{18}
$$
The constants and the modulus of absolute continuity may depend on the fixed number of groups and their clearances.

To prove (17) use the continuation in (2) with the same external variable $t$ in **each** gap between successive groups. At real parameters the starting times are the successive multiples of $t+dz$. The opposite order has all external gaps $-t-2dz$. Reduce the disc radii by a constant depending on $m$ to keep all the pairwise commutations. The real gluing and Taylor proof go through since all gaps have the same positive imaginary part in the upper order. For the derivative bound of order $p$ at $iv$ one can simply use the circle of radius $v/2$ in that variable before continuing. At $t=-dz$ all first entries coincide and all second entries coincide, giving the expansion stated above by boundary uniqueness. Bound (3) for $k=0$ holds with changed constants by reserving a fraction of every intervening heat on each adjacent group and using (10) of the separated row estimate on the finite string of individual entries. With $B$ and single rows the real gluing needs only $t$, using the placement of $B$ at its own intermediate time.

On the outer edges of the second rhombus in the proof of (12), allocate a third of each intervening heat to each adjacent group. Use (7) on the ends and take operator norms of the intervening factors. Thus at an interior group $j$ one can use the weights
$$
            \left\|T_s (W_{\alpha_j}-p_{\alpha_j} T_d)T_s\right\|,
                  \qquad s=\tfrac13 v ,
$$
or their adjoint counterparts, where $v$ is the available gap heat. At large $s$ retain at most one unit. The sum is at most $C e^{C s^{-5}}$ by (27). The smaller heats and the tip portions use the variation error just as for (12). The single-row version with $B$ has the same proof. The orders of multiplication of the intervening factors do not affect the bound.

For fixed $s>0$ the weights are uniformly absolutely continuous in $\pi_j$. Here are details for sums over small events, since control of individual operator norms alone would not justify the assertion. Pad the histories to a common interval $[-u,u]$, $0<u<s/2$, for $d<u$. In the padded formula the two end heats are $s-u$ and $s-u+d$. The vector measure with values $T_{s-u}Y_E T_{s-u}$ for events of this fixed interval has bounded variation by (27). It is countably additive in norm. Indeed its values tend to zero in norm on events of probability tending to zero by the compact sandwich proof of [the window estimate (13)](YM4_Sharp_Slices.md#uniform-convergence-of-predictions-as-the-observation-window-shrinks). Its finite scalar variation is therefore absolutely continuous in the selected probability. The remaining heat is contractive. The subtracted terms add at most the event probability. This proves the assertion for every partition in the window, also in the reverse order. Alternatively, truncate the common finite-rank approximants in (29) in variation, then use the rank times the supremum over bounded functions of the event for the retained range.

For fixed positive heat these bounds persist under finite products of the weights. For example truncate each density at height $K$, using uniform absolute continuity and the total mass bound to make the removed mass small uniformly as $K$ increases. In the rhombus integral combine these product measures with the fixed marginal probabilities outside $I$. After multiplication by the tip suppressor the masses, including the end constants, are dominated by a fixed integrable function. This gives the measures $\eta$ in (17), with uniform absolute continuity by dominated convergence. Equation (8) on the first end gives (18) in the same integral. All choices of $a,b$ in a given $I$ are legitimate because only the real commutations were used to fix the order.

We now prove the precise version of (14) needed for $m$ groups. For $\mathcal D=\{d\pi/d\mu<1/2\}$ and each index $j$ set
$$
            p_j^*(\alpha_j)=\mu(\mathcal D\mid\alpha_j).
$$
Then
$$
                     \|p_j^*\|_{L^2(\pi_j)}=o(1/L).              \tag{19}
$$
Fix $j$ and write $p=p_j^*$, $b_0=\|p\|_2$. Positivity gives
$$
             b_0^2\le 2(\mu-\pi)(p\,1_{\mathcal D}) .
$$
For terms containing $j$ choose $a=j$ in (17). For terms missing $j$ integrate it in its own marginal first. Both bounds cost at most $C b_0/L+C L^{-6}$. Hence $b_0\le C/L$.

For $j\in I$ restrict first to $p>\epsilon$, of probability at most $C/(\epsilon L)^2$. Use (18) to get $o(b_0/L)$ for fixed $\epsilon$, apart from the variation error. On $p\le\epsilon$ use Cauchy–Schwarz on the measure in (17). For each such $\alpha_j$, the section of $\mathcal D$ in the other variables has product probability at most $\epsilon$. Its probability under $\pi_b\otimes\eta$ is bounded by a common modulus $\theta(\epsilon)\to0$. Thus the integral in (17) costs at most $C\sqrt{\theta(\epsilon)} b_0$. For $j\notin I$ integrate in $\alpha_j$ separately. At $p>\epsilon$ the first-norm integral of $p$ is $o(b_0)$ by the probability bound. At $p\le\epsilon$ the same section estimate applies to $\pi_a\otimes\pi_b$ times the remaining measures. This proves (19) by sending $L$ to infinity first and $\epsilon$ to zero last. In particular $\mu(\mathcal D)=o(1/L)$. No estimate of order $L^{-2}$ for its total probability has been needed here.

Finally take the true centred $w$ of (15) and clip at $k_d L$ as before. By (19) choose $k_d$ slowly enough that each one-group marginal $f_j$ in the product law satisfies $\delta_d(f_j)\to0$, by exactly the conditional difference argument of (16). For any fixed $c>0$,
$$
         \mu_0(|w|>c L)\le\mu(\mathcal D)
                    +2\pi_0(|w|>c L)\longrightarrow0 ,
$$
where the subscript indicates the first row. Therefore for each fixed clipping multiple $k$ the integrals in (17) for the clipped function divided by $L$ tend to zero, by uniform absolute continuity and boundedness. One may choose $k_d\to\infty$ sufficiently slowly for this to persist. This choice works uniformly for the unit ball of $B$ with a fixed clearance, since the upper measures in (17) are independent of $B$. For a centred $B$ the terms with only one centred group are precisely $\omega(B f_j)$ up to subtracting scalar means. They tend to zero by (AM) and (16). All higher terms vanish by (17). The true first-norm clipping error tends to zero and the same graph core and compactness argument proves (1).

The constants in this proof use fixed spatial gaps. It permits a finite collection of patches large enough collectively to meet every equator. It does not control a partition into touching patches by sending these gaps to zero.

## A finite-drop bound at every length

There is also a quantitative result as the output heat tends to zero. Keep the same fixed number of groups and fixed positive clearances, and put
$$
            K=\inf_{c\in\mathbb R}\|w-c\|_\infty,\qquad
            \delta=\langle a,(1-T_d)a\rangle .
$$
The norm is on the product of the separate outcome spaces, with zero marginal branches removed. We have
$$
 \boxed{\displaystyle
        D_w(s,d)\le C\frac d s\,\delta
                    + C d\,\frac K{\sqrt L}\sqrt\delta ,
                       \qquad d\le s\le1 .}                       \tag{20}
$$
In particular (AL) holds on this class whenever $K^2\le C_0 L\delta$, with no presentation cost. More locally the same conclusion holds at lengths satisfying $s^2 K^2\le C_0 L\delta$. For general $R$ the second term has $d/R$ in place of $d$, and the latter condition uses $(s/R)^2$. A fixed ratio $K^2/(L J)$ also suffices for the full length range, by the equivalence argument below.

We prove two estimates for the simultaneous motion. Fix a real representative with supremum $K$ after subtraction of a constant, initially on finite partitions. Number the groups from $1$ to $m$. Translate group $j$ in space by $u e_j$ and write $A(u)$ for the joint function of the displaced partitions. Write $c_0$ for the product mean at a single row, which is the same at every placement. On a common complex disc $|u|\le b$ with $b>0$ independent of $d$, the following real-axis expressions admit holomorphic extensions satisfying
$$
 \begin{split}
  F(u)&=\langle A(u)1,(1-T_d)A(u)1\rangle,\qquad
                 |F(u)-\delta_{\rm prod}|\le C K^2/L,\\
  &\|T_1(A(u)-c_0)1\|\le C K/\sqrt L .                            \tag{21}
 \end{split}
$$
Here $\delta_{\rm prod}$ is the drop computed on the product of the separate two-time laws. The norm in the second line is of the holomorphic vector. The first line continues a scalar from the real axis. The proof of (21) is needed because the number of terms in an expansion of $w$ can be arbitrarily large.

### Continuing the displaced probabilities

Use two real parameters $v,w'$ for the motion, assigning to group $j$ the spacetime translation
$$
       x_j(v,w')=\big(6j(v+w'),(v-w')e_j\big).
$$
Choose a real rectangle so small that all cross-group commutations have a common positive margin. For either one of the two variables $r$, with the other real and fixed, write $x_j=x_j^0+r V_j$. The time component of $V_k-V_j$ is at least $6$ for $k>j$, and its spatial component has length at most $2$. Thus this difference remains strictly future timelike even after subtraction of twice the time unit $e_0$.

For each table of two-time joint outcomes the real expression uses the expectation of two products at gap $d$, with both products translated group by group in this way. Expand as in (17) by centring the active group histories. At real internal parameter $z$ and real $r$ each active group gives two entries with gap $dz$, starting at $x_j$. The assertion about this expansion at $z=i$ follows by continuation as follows. For each nonempty subset take its increasing order, with the gap from the last entry of $j$ to the first of the next active group $k$ equal to
$$
            x_k^0-x_j^0+r(V_k-V_j)-dz e_0 .
$$
Put $r=t+dz$. For $\operatorname{Im} t,\operatorname{Im}z\ge0$ the imaginary parts of these gaps are future causal. For the opposite order put $r=-t'-dz$ so $t'=-t-2dz$. The same cone condition holds when $\operatorname{Im}t',\operatorname{Im}z\ge0$. At real parameters the two orders agree near zero. The continuation proof of (2) now applies in $t$ and $z$ with these spacetime translations. Its only norm input for existence is the spectrum condition on each intervening translation. For fixed small real $r$ restrict the continuation to $t=r-dz$. At small real $z$ reordering gives the original two products with one intervening translation $dz e_0$. Boundary uniqueness gives their heat pairing at $z=i$. For centred entries this assertion follows also by expanding the subtractions into identity readings. No imaginary displacement has been made in the original measurement law.

The bound (3) with $k=0$ applies unchanged, since on the first rhombus every intervening imaginary translation has time excess over spatial length at least $c\rho$ on the appropriate edge, by the strict inequalities on the velocities. Such a translation can supply an ordinary heat of that length by the spectrum condition. At $z=i$ use now a second rhombus in the $r$ plane about zero with fixed small real half-width. On edges with $|\operatorname{Im}r|\ge2d$, take the corresponding order. Each intervening translation supplies at least $c|\operatorname{Im}r|$ of ordinary heat. Apply (7) at the ends and (27) in the middle exactly as for (17), using the supremum $K^2$ of the joint coefficient. A term with at least two centred groups costs
$$
                e^{C|\operatorname{Im}r|^{-5}} K^2/L
$$
on these edges, with the smaller heats covered by (27) as before. On the tip portions use (3). The same tip suppressor as in (12) and division on a smaller disc give $C K^2/L$. Single active groups have zero expectation. For the single-row product use the same proof with zero internal gap. Subtracting the two expressions proves the first bound of (21) on each of the separate complex discs.

### Continuing the heated joint column

After subtraction of the product mean, the single-row table expands into terms with at least one centred group. On the real diameter take the active groups in increasing order. For complex $r$ in the upper half-disc continue the vector starting with $T_1 U(x_j)$ at the first active group $j$, followed by its centred projection and the successive translation differences and centred projections. The initial operator retains at least half a unit of heat if the disc is sufficiently small. Here $U(x)$ denotes the spacetime translation. On the lower half-disc take decreasing order. Real commutation glues the two continuations. On the rhombus edges, bound the **squared norm** of each active-subset sum. The two copies of the last active projection next to the vacua provide both ends for (7). Every interposed centred projection has heat on both sides. At the turn between the two copies use the reserved initial heat. This also supplies the two ends if just one group is active. The intervening translations after reserving the heats are contractions. The two coefficient lists together have supremum at most $K^2$, so the same fourth Schatten estimate and (27) give $e^{C|\operatorname{Im}r|^{-5}} K^2/L$ for this squared norm. For each fixed finite family the vector is bounded up to the tips before suppression. The maximum principle with the tip factor proves the second estimate on a smaller separate disc.

To obtain the pure spatial motion set $v=u/2,w'=-u/2$. Both preceding estimates extend to a common complex neighbourhood in the two parameters. Indeed use a smaller real rectangle and expand in the two Chebyshev variables. For either the scalar difference or the vector, bound a coefficient by continuing just the coordinate with the larger degree onto a fixed ellipse in its disc. For degrees $j,k$ the bound is the asserted majorant times $C e^{-c\max(j,k)}$. Summation on smaller ellipses gives the claimed extensions and bounds. This establishes (21).

### Reproduction on the displacement interval

Let $m_d$ be the [local energy multiplier in (AM)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#joint-observables-on-both-polar-regions) and write $z(u)=m_d(H)^{1/2}A(u)1$ for real $u$. On a smaller symmetric interval about zero,
$$
    \|z(u)\|^2\le C F(u)\le C(\delta+u^2 K^2/L),\qquad
    (z(u),z(u'))_{\mathbb R}=0\quad (|u-u'|>C_*d).                \tag{22}
$$
For the first bound use $F(u)+F(-u)$, positivity and the second derivative of the **difference** in (21). For the second, distinct groups have the fixed margin, and a group and its own translate have the required small time margin by (AM) along its own axis. Every pair of projections in the two joint observations then commutes, permitting the energy identity for the two whole functions.

On the disc the spectral cutoff $Q_\lambda=1_{[0,\lambda]}(H)$ of $z$ has holomorphic norm at most $C\sqrt{d\lambda}\,e^\lambda K/\sqrt L$ by (21). Use the real polynomial reproducing kernel of [the displacement proof (DE)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#coherent-sums-of-arbitrary-products-on-separated-sites) of degree $n$ on a fixed interval inside half this disc. Its first norm is bounded, its squared second norm is $O(n)$ and its second moment against the square is $O(1/n)$. Taylor approximation costs at most $C 2^{-n}\sqrt{d\lambda}\,e^\lambda K/\sqrt L$. The squared norm of the average of $z(u)$ with this kernel is bounded by $C d$ times the integral of the squared kernel times $\|z(u)\|^2$, by (22) and the interval length $2C_*d$ in the double integral. This gives, for $n\ge C(1+\lambda)$,
$$
          \|Q_\lambda z(0)\|^2\le C d(n\delta+K^2/(Ln)).
$$
Choose the ceiling of $C(1+\lambda+K/\sqrt{L\delta})$ when $\delta>0$. The zero case is automatic. Since $m_d(E)\asymp1-e^{-dE}$, integration against $s e^{-s\lambda}\,d\lambda$ proves (20). Bounded measurable tables follow by approximation preserving the supremum on the product probability space, for instance by conditional averages on refining finite rectangles and absolute continuity of the joint law there. For countably generated sharp partitions one can also use simultaneous approximation in the true and product laws with the common bound. For $d$ above the fixed smallness threshold, (20) follows after increasing $C$ by monotonicity.

In particular $C_r\le (r/d)D_w(r,d)$ gives
$$
         J\le C\big(\delta+(K/\sqrt L)\sqrt\delta\big) .
$$
If $K^2\le C_0 L J$, the second term can be absorbed by the elementary product inequality, giving $J\le C'\delta$ and hence (AL). At $J=1$ a violating sequence with maximising length $r$ must have $r K\sqrt{\delta/L}$ bounded below. This conclusion is independent of the number of label outcomes.

## A sharper error for two groups

For two groups one can replace the error term of (20) by
$$
          C d\,\left(\delta\log(2L)+\frac K L\sqrt\delta\right).
                                                                    \tag{23}
$$
The two errors may be minimised. In particular for $s\le1/\log(2L)$ and $K^2\le C_0 L^2\delta$ this gives (AL) at that $s$. The gain over (20) comes from keeping the square of the change, including its size in the product law.

Indeed in (21) continue the expectation of the table
$$
         D=\tfrac12 |w(X_0,Y_0)-w(X_d,Y_d)|^2 .
$$
At real parameters its expectation is the initial drop of the translated function. To check this also for different real time shifts of the two groups, expand the square. The first two terms are equal by vacuum invariance and the mixed term is the heat pairing, by the real reordering and continuation in (21). No joint probability on the different real times is used. In the product of the original Euclidean history laws, $\|D\|_2\le\sqrt{2}K\sqrt{\delta_{\rm prod}}$. With two groups there are no intervening weights in (17). The proof of (21) with (12) therefore gives throughout the smaller disc
$$
    |F(u)-\delta_{\rm prod}|
               \le C\left(\frac K L\sqrt{\delta_{\rm prod}}
                                      +L^{-6}K^2\right).
$$
At zero this gives $\sqrt{\delta_{\rm prod}}\le C(\sqrt\delta+K/L)$. Cauchy's derivative estimate on the difference now permits the replacement
$$
            K^2/L\quad\longmapsto\quad
                 C\left(\delta+K^2/L^2\right)
$$
in (22). Keep the original vector remainder in the reproduction argument. For $n\ge C(1+\lambda+\log(2L))$ its square is at most $C d K^2/(L^2 n)$, by the extra logarithm in the degree. The resulting bound is
$$
                \|Q_\lambda z(0)\|^2
                    \le C d(n\delta+ K^2/(L^2 n)).
$$
Adding $C K/(L\sqrt\delta)$ to the degree and integrating yields (23). The logarithm here is the cost of using the older estimate on the analytic vector, not of the comparison of the initial changes.
