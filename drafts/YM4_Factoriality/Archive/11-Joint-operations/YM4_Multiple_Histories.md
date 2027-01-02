# A probability comparison with several sharp polar groups

All data below are the [actual sharp Wilson measurements in a selected vacuum](YM4_Polar_Histories.md). Work in units $R=1$, with $L=1+\log(1/d)$. Fix a finite number $m$ of polar groups at positive mutual clearances, with possibly different axes. The labels in each group are taken at times $0,d$, or just at time zero. Write $\pi$ for their joint probability and $\mu$ for the product of the separate group marginals, keeping each group's time correlations. We also permit one group to consist of a regular grid of translates along its own polar axis over a sufficiently short line segment. In that case let $H_0$ be the inverse step, increased to at least one, and require $H_0\le L^{1/4}$. With no grid put $H_0=1$. All the other groups consist of one polar region each, of width at most a fixed multiple of $d$.

For every $\epsilon>0$ and every joint table $D$,
$$
  \boxed{\displaystyle
        |(\pi-\mu)D|\le C_\epsilon \sqrt{H_0}
           \left(L^{-1+\epsilon}\|D\|_{L^2(\mu)}
                      +L^{-5/2+\epsilon}\|D\|_\infty\right).}     \tag{1}
$$
The number of outcomes does not enter the constants. The grid still counts as one region for the intergroup separation. The same estimate applies to a bounded enlargement of each region's width within the polar geometry. The two arguments in the error are different. In particular no bounded density of the joint law with respect to the product law is assumed.

We prove this first on finite sharp partitions after the ordered limits. The facts about short histories needed below use the original Wilson law, including its two end conditionings. The real time translations in the proof apply to the reconstructed bounded operators only. Write $U(t)=e^{itH}$, $T_s=e^{-sH}$ and $\alpha_t=\operatorname{Ad} U(t)$.

## Passing two histories through each other on bounded energies

For a table $D$ in one group denote by $W_D$ the operator $\sum D_{ij} P_i T_d Q_j$ and by $W_D(z)$ its version with $U(dz)$. In particular the operators $W_D$ have norm at most $\|D\|_\infty$ by the joint row law. Allow any two groups with a fixed commutation margin $g$. Their tables have supremum at most one. For $P=1_{[0,M]}(H)$ with $M=d^{-1/4}$, and a smooth compact time density $f$ supported in a fixed sufficiently small subinterval of the clearance, one has
$$
   \left\|P\left[ W_1,\int f(t)\alpha_t(W_2)\,dt\right]P\right\|
          \le C d\left(\|f'\|_1+ M\|f\|_1\right).               \tag{2}
$$
The same holds under small additional time displacements, or with a word adjointed. The external energy cutoffs in this assertion are essential to this proof.

Use the continuation of
$$
            F(z,t)=P W_1(z) U(t) W_2(z)P .
$$
The real reordering now gives the opposite expression
$$
       P U(t+dz) W_2(z) U(-t-2dz) W_1(z) U(t+dz)P .             \tag{3}
$$
The two outside powers are entire on the indicated spectral spaces. Hence the proof of [the two-variable continuation (2)](YM4_Polar_Histories.md#two-interleaved-observations) applies to all matrix elements on the same fixed discs. For real $z$ the reversed continuation costs a factor $e^{CMg}$ on the lower semicircle. Include this in the finite presentation bound in the Taylor argument, which does not change the radii. For $z=i$, throughout the strip $-2d\le\operatorname{Im}t\le0$ and a sufficiently small fixed real interval the bound on $F$ is at most $C$. In fact the upper horizontal boundary has norm at most one and the lower at most $e^{2Md}$. On the short vertical sides the deformation in (3) of that calculation costs at most $\exp(C d^{-6}+C_g M)$. For the end inputs use
$$
            \|W_D(z)\|\le \exp(C(d\,\operatorname{Im}z)^{-6})
$$
for $0<\operatorname{Im}z\le3$, by summing the leftmost projection with its row of coefficients and using [the incoming-vector sum (10)](../10-Time-faces/YM4_Separated_Rows.md#the-estimate-on-arbitrary-incoming-vectors) on the right. In the deformation the exterior powers of (3) cost at most $e^{C_g M}$. The exponentially small harmonic measure of the short sides on the middle half of the real interval absorbs both exponents. All these bounds are uniform in the input and output unit vectors.

Integrate $f(r) F(i,r-i u) U(-r)P$ on the real line. Moving $u$ from zero to $2d$ costs the right side of (2), by holomorphy and integration by parts in $r$. At the lower boundary (3) gives the reversed product with two extra $U(-id)$ on the outer spectral spaces, at additional cost $C d M\|f\|_1$. This proves (2). An adjoint is the word of the conjugate reversed table. This proof moves neither a high-energy error nor an unrenormalised insertion through an inverse heat.

## An observation made in the middle of an ordered product

Take an ordinary, non-grid group $j$ and an event $E$ in its two-time partition, of probability $p$. Write $V_0,V_d$ for the stationary row isometries of [the selected probability construction (27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). For a vector $\xi$ put
$$
        m_\xi(E)=\max_{\ell=0,d}
                     \mathbb E_\pi [1_E |V_\ell\xi|^2].
$$
Here the expectation uses the ambient probability, including the full rows, not just the displayed finite labels.

Set $s_0=(\log L)^{-1/8}$ for sufficiently large $L$. Consider a vector $\xi$ which is a linear combination of products
$$
         U(z_1) B_1 U(z_2)B_2\cdots U(z_k)B_k 1 ,
                \qquad B_l=W_{D_l},\quad \|D_l\|_\infty\le1.    \tag{4}
$$
Allow reversed adjoints, products of uniformly bounded length, and a sum of absolute coefficients at most $L^A$ for fixed $A$. Each group used is separated from $j$ with the given fixed margin, also after translating $j$ over a short fixed line interval. The sum of real displacement magnitudes and the sum of imaginary lengths in a product are sufficiently small relative to this margin. Each gap has imaginary part at least $c s_0$ for a fixed $c>0$. More precisely a common positive real offset of the starting positions is allowed within the same clearance. A vacuum term is allowed. Choose $s$ proportional to $s_0$ small enough to leave at least half of each initial heat. Then for every $\epsilon>0$ and $n$,
$$
      m_\xi(E)\le C_{\epsilon,n,A} L^\epsilon
             \big(p+L^{-1+\epsilon}\big)
                                  \|T_{-s}\xi\|^2+L^{-n}.       \tag{5}
$$
The inverse shift here only shortens an explicitly retained heat. The inequality is simultaneous for every event. In (4) and below an identity history can be used to account for an unused internal gap.

### Concentration for two observation times

The probability estimate (5) of [the occupation proof](YM4_Polar_Concentration.md#occupation-of-a-rare-outcome) holds for the event $E$ of a two-time history in place of a projection on one row. We only need the following version. For every $\epsilon>0,n$, on a regular grid of $\lfloor L^{1-\epsilon/2}\rfloor$ positions in a short fixed interval, the probability that its frequency exceeds $16p+L^{-1+\epsilon}$ is at most $L^{-n}$. Use $\epsilon<1/2$. The proof by random halves there uses only commuting **ordinary events** and an upper bound on the covariance of two half events. For any disjoint index sets the latter is at most
$$
           C L^{-\epsilon/2} \sqrt{p_1 p_2}+C e^{-c/\sqrt d}
$$
with $p_i$ their probabilities. Indeed apply [the two-time grid estimate (2) and the circle proof of (3)](YM4_Polar_Interaction.md#histories-on-a-finite-set-of-parallel-copies) with the full grid bound in (2), instead of its four-position version. The inverse spacing is $O(L^{1-\epsilon/2})$. The angular integral of the remaining logarithm costs $O(1+\log L)$, which is smaller. To reach the coefficient $L^{-\epsilon/2}$ from a fixed small probability one first needs $O(\log\log L)$ squarings. Take $k=\lceil\sqrt{\log L}\rceil+C_{n,\epsilon}$ stages and thresholds multiplied successively by $1-1/(4k)$. The smallest subset size times the smallest threshold is at least $c L^{\epsilon/2}/2^k$, enough for the hypergeometric bound. Starting at most $1/8$, the squarings reach $O(L^{-\epsilon/2})$ before $k/2$ stages and the remaining steps gain any fixed power. The additive exponential error is negligible throughout, for instance by bounding it by $L^{-2n-10}$ at each step. This proves the assertion for any origin of the grid.

### Transporting the exceptional event through the other histories

Write $Q$ for this ordinary exceptional event and $W_Q$ for its history operator, with the whole grid in one table. The operator is contractive and $\|W_Q1\|\le\sqrt{\pi(Q)}$. Its entries commute with the other groups over fixed time margins. First smooth every $B_l$ in (4) by a fixed smooth probability density scaled to $\Delta=d^{1/8}$ in real time. On the real diameter of the simultaneous continuation $z_l=\operatorname{Re}z_l+\zeta\operatorname{Im}z_l$, each product on the vacuum is a product of real translates of these smooth operators. On a fixed interval $|\zeta|\le c_0$ all offsets lie in the commutation margins. Call the resulting vector $\psi$. Every partial product on the vacuum, also of adjoints, has norm at most one and generator norm at most $C/\Delta$, by differentiating the common translation. Its energy tail in norm above $M$ is at most $C/(M\Delta)$.

In $\langle\psi,W_Q\psi\rangle$ commute $W_Q$ to the right one factor at a time by (2). At each move the two vectors adjacent to the commutator are partial products of this kind. Removing the two spectral tails costs $O(d^{1/8})$. Therefore
$$
             |\langle\psi,W_Q\psi\rangle|
                          \le\sqrt{\pi(Q)}+C d^{1/8}.
$$
In the ambient probability space the left pairing before absolute values is $\mathbb E[1_Q\overline{V_0\psi}V_d\psi]$. Its difference from either end-square integral is at most $C d^{1/8}$ by the heat spectrum and the stated generator norm. Conditioning at the first end also gives $\|W_Q\psi\|^2\le\mathbb E[1_Q |V_d\psi|^2]$. Thus the vector after $W_Q$ is small in ordinary Hilbert norm on that real interval.

For the smoothed product the vector is bounded by one in the upper $\zeta$ half-plane. The interval has fixed positive harmonic measure at $i$, so the two-constants inequality gives $\|W_Q\psi(i)\|\le C(\pi(Q)+d)^c$ for some fixed $c>0$. Restore the original operations at the positive imaginary lengths. This changes each product by at most $C\Delta/s_0$, by moving the unitary translations of a smoothed operator onto its two neighbouring positive heats, or onto the vacuum at the last end. Thus by taking the probability power sufficiently large we have $\|W_Q \xi\|\le L^{-n'}$ for arbitrary fixed $n'$, even with the specified coefficient cost. Since $\|H\xi\|\le C L^A/s_0$, the end-square comparison again gives $m_\xi(Q)\le L^{-n'}$ after increasing the powers. These estimates are uniform over the origins and the events.

Average the frequency estimate in the grid origin over one spacing. The integral of $\mathbb E[1_{E_u}|V_\ell \xi|^2]$ over a fixed short line interval about zero is bounded by a constant times $(16p+L^{-1+\epsilon})\|\xi\|^2+L^{-n'}$. For each end the integrand is nonnegative and continues to a spatial disc of radius $c s$ with bound $\|T_{-s}\xi\|^2$. Indeed move the spatial translations to the two row vectors and use the forward cone. Reproduction on a subinterval of length comparable to $s$ as in [the proof of (6)](YM4_Polar_Concentration.md#a-conditional-bound-seen-from-a-separated-group) costs $C_{n',A}(1+\log L)/s$ and an arbitrarily small inverse power. This proves (5). A single-row event uses the same proof by ignoring a time, or by direct commutation on the diameter.

## Estimating a string at positive separations

We write $L^{o(1)}$ in uniform upper bounds to mean a cost at most $C_\delta L^\delta$ for each $\delta>0$, for the fixed number of groups. A finite number of such factors is allowed by using smaller exponents initially. Every discarded variation below can be made $O(L^{-A_0})$ for any fixed $A_0$. Norm variation of a map on a table means the sum of the norms of its images on the individual label indicators. In particular this error convention is stable when used on one slot of a joint table of supremum one and the other slots have variation $L^{o(1)}$.

Take $k\ge2$ active groups in an order with the optional grid at an end if present. Each active group uses
$$
             W_{j,i}^0=W_{j,i}-p_{j,i}T_d
$$
at label $i$, with $p_{j,i}$ its single-group history probability. This is the operator of the centred indicator. In the single-row version use duration zero. Put
$$
    a_{\mathbf i}=\omega(W_{1,i_1}^0 U(z_1) W_{2,i_2}^0
                                     \cdots U(z_{k-1})W_{k,i_k}^0). \tag{7}
$$
Assume the gaps have imaginary parts at least $c s_0$ and stay within the fixed small range in (4). Write $h_j=1$, except that $h_j=H_0$ at the optional grid. One of the endpoints, say $b$, may be restricted to an arbitrary set of its labels of probability $p_B$, taking $p_B=1$ if there is no restriction. The table on the remaining indices may still depend jointly on all of them. For each such string we prove the following.

* There are sets $E_j$ of middle labels, one per middle group, with probabilities at most $L^{-1+o(1)}$. Away from their union the pairing with $D$ costs at most
$$
           \sqrt{H_0} L^{-1+o(1)}\|D\|_{2,\mu}
                              +O(L^{-A_0})\|D\|_\infty .         \tag{8}
$$
* For **any** middle label set $E$ of marginal probability $p_E$ the sum of the absolute entries with that restriction and the endpoint restriction costs at most
$$
      \sqrt{H_0} L^{-1+o(1)}\sqrt{p_B}
                        (p_E+L^{-1+o(1)})+O(L^{-A_0}).           \tag{9}
$$

### Finite-dimensional ranges with actual history representatives

Take $r=c s_0/8$ small enough to reserve heat $r$ on both sides of each slot and still leave at least $4r$ in each gap. Write $S_{j,i}=T_r W_{j,i}^0 T_r$ and $R_j=U(z_j-2i r)$. Both inserted outer heats on the vacuum are free. The variation of each $S_j$ is $L^{o(1)}$ by [the operator sum (27)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors). Moreover up to the stated variation errors we may replace the map on each slot by
$$
        f\mapsto\sum_{a\le q}\ell_a(f) S_j(f_a),\qquad
       q\le L^{o(1)},\quad \|\ell_a\|_{(\ell^\infty)^*}\le1,
                       \quad \|f_a\|_\infty\le2 .                \tag{10}
$$
Use (29) there with retained energy $C_{A_0} r^{-1}\log L$. The rank and all fixed multiples of the exponent $E^{5/6}$ cost $L^{o(1)}$ since $r^{-1}=O((\log L)^{1/8})$. Summing dyadic errors gives the variation version. Take a basis of norm one with dual norms one in the quotient by the kernel of this approximant and lift with cost two to get (10). Indeed the first approximant agrees before and after this domain map, and composing the variation residual with it costs at most $2q$ times its norm by summing the scalar rows. This works also on tables supported in any specified set, taking the lifts within that support. Centring adds at most one rank if made after the initial approximation.

At every cut immediately after $R_j$, the actual prefix vectors, in left-to-right order as bras, can be projected onto a Hilbert space of dimension $L^{o(1)}$ with variation error $O(L^{-A_0})$. Its orthonormal basis vectors as kets are of the form (4) with polynomial coefficient cost. To see this first use (10) on each preceding slot. The approximated prefix is a sum of $L^{o(1)}$ actual product vectors with scalar coefficient rows of total variation $L^{o(1)}$. Reversal and adjunction keep positive gap heats. Use the left singular vectors of the matrix having these product vectors as columns, keeping singular values above $L^{-A_0-2}$. The omitted part costs at most that cutoff per column in norm, and retained unit vectors use at most a polynomial coefficient cost by the singular vector formula. The identity subtractions in centred tables are allowed in (4) since the corresponding constant table gives the intervening heat. This proves the claim. The size of the cut space does not depend on the number of outcomes.

### The sets of small probability

Insert all these prefix projections into (7). The resulting error in total variation is $O(L^{-A_0})$, with a larger starting power if necessary. Indeed insert them from right to left, so the prefix at the new cut is still the original one, and use full norm variation on all the later slots. Expand in their orthonormal bases. At an endpoint each scalar row has a decomposition into a density of second norm $L^{o(1)}\sqrt{h_j/L}$ in its own probability and an error of arbitrarily small inverse-power variation. In fact its functional on tables is bounded by that coefficient times the second norm plus $O(L^{-A_0})$ times the supremum, by (2) at heat $r$. The decomposition follows by extending the functional on the diagonal in the sum of these two normed spaces with sum norm. The same bounds apply to the adjoint order.

Consider a middle slot. Its scalar entries take the form
$$
                 c_i=\langle T_r u,W_{j,i}^0 T_r v\rangle
$$
where $u$ is one of the preceding prefix unit vectors and $v$ has norm at most one, including the following $R_j$. Only $u$ needs a history representation. Write $a=T_r u$, $b=T_r v$. For the uncentred word the ordinary two-row law gives
$$
      |\langle a,W_{j,i} b\rangle|^2
        \le \mathbb E[1_i |V_0a|^2]\ \mathbb E[1_i|V_db|^2].    \tag{11}
$$
For $a$ the first measures in (11) obey (5), since a retained initial heat can be used to keep the norm in (5) at most one. Fix an arbitrarily small $\epsilon'>0$. Exclude the atoms where this first measure exceeds $2 C_{\epsilon'} L^{\epsilon'} p_{j,i}$. By applying (5) to their union the excluded probability is $O(L^{-1+\epsilon'})$. Enlarge this union over the $L^{o(1)}$ preceding basis vectors. On its complement $\sum |c_i|^2/p_{j,i}\le L^{o(1)}$ by summing the second measures and including the centring term. We may fix $\epsilon'$ as small as necessary for the requested final exponent. Thus all the scalar rows of the tensor expansion have the required second norms on the retained sets. Multiplying their norms within each term, summing the $L^{o(1)}$ terms and using Cauchy–Schwarz on the product probability proves (8).

### Reaching a specified middle slot from both ends

To prove (9) use **no** middle projections. Instead use (10) at every slot other than the one with the specified event $E$, preserving the endpoint restriction in the domain of (10). For each resulting term the two vectors immediately adjacent to the remaining $W_{j,i}^0$ have representations (4), including an initial spare heat. Even after shortening that heat by $r/2$, their norms are bounded by
$$
        L^{o(1)}\sqrt{h_1/L},\qquad L^{o(1)}\sqrt{h_k/L}
$$
respectively, with an additional factor $\sqrt{p_B}$ at the restricted end up to an arbitrarily small inverse-power error. Indeed apply (2) to the last active word acting on the vacuum. Each table has bounded supremum, and at the restricted end its initial second norm is at most $2\sqrt{p_B}$ before centring. All subsequent whole words are bounded, and the retained initial heat does not take away the vacuum-end heat.

Apply (11) and Cauchy–Schwarz over $i\in E$ using (5) on **both** adjacent vectors. This gives the product of the preceding two norm bounds times $L^{o(1)}(p_E+L^{-1+o(1)})$, with an arbitrarily small variation error. The subtracted mean is bounded by $p_E$ times their norm product. Sum over the finite-rank terms with the absolute scalar coordinate sums of (10). This proves (9). In particular the bad-label cost can be estimated using different projections than those used for (8).

## Returning to the original two times and changing the order

Expand the joint probability by centring each history as in [the finite-group continuation (17)](YM4_Polar_Histories.md#any-fixed-finite-number-of-separated-groups). For a fixed active subset of size at least two the other groups are integrated out with their individual probabilities. This decreases the two table norms. A subset of size one contributes zero and the empty subset gives $\mu$. It suffices to estimate the active term. Its value at the original times is independent of the order of the active groups by the real reordering and boundary uniqueness in that proof.

We detail a discretisation of the contour, since the small exceptional label sets of (8) can depend on the point where the order is evaluated. Use the same external gap $t=-id+a w$ at each successive pair, with $a>0$ sufficiently small for the clearances. At $w=0$ this is the original term. On a thin rhombus with real vertices $\pm1$, multiply the function by $\exp(-C(1-w^2)^{-9})$ and use Cauchy's formula at zero, dividing by the nonzero centre value. For single rows drop the $-id$. With $\rho=1-|\operatorname{Re}w|$, the edge parts with $\rho\le s_0$ have total contribution $O(L^{-A_0})\|D\|_\infty$. In fact where the available heat is at least a fixed multiple of $\rho$ use the full variation bound $\exp(C'\rho^{-5})$ from (27). Nearer the tips at $\rho=O(d)$ use the narrow-strip bound $\exp(C'd^{-6})$ from (3) of the polar history proof, with the fixed number of groups. In the intermediate part with $a|\operatorname{Im}w|\ge 2d$ the original or opposite order has the required heat. Choose the angle small enough for ninth-power suppression. Since $s_0^{-9}=(\log L)^{9/8}$, the claimed tail follows.

On the remaining straight segments the integral can be replaced, to the same variation accuracy, by a sum over $L^{o(1)}$ points with a bounded sum of absolute weights, **independent of the labels and of $D$**. Indeed subdivide dyadic ranges of $\rho$ into a fixed number of pieces each, short enough that each piece is in a concentric disc of twice its radius with available heat at least $c'\rho$. The integrand including the Cauchy denominator has a holomorphic bound of the form $C\exp(C'\rho^{-5})\|D\|_\infty$ there, decreasing the piece length so that the tip factor stays bounded. Taylor approximation of degree $C_{A_0}(1+\log L)$ costs $O(L^{-A_0})\|D\|_\infty$. A positive quadrature exact for this degree exists on each real segment parameter with at most the degree plus two nodes, by taking the convex hull of the moment curve. Its error for the integrand is bounded by twice the polynomial approximation error times the length. Equivalently apply it to the entire integrand and include the Cauchy factor in the final scalar weights. The nodes have gaps of imaginary length at least $c s_0$ in one of the two orders. The reversed order on the lower edges preserves the endpoint pair.

First choose any order with the optional grid at an end. Take the union, separately at each middle coordinate, of all exceptional sets of (8) at the finitely many nodes. Each such union has probability at most $L^{-1+o(1)}$. Apply (8) at every node to the table supported off these unions, obtaining (8) for this part at the original times. Split the rest disjointly by its first exceptional coordinate in the chosen order.

For each of these remaining tables, now **at the original times**, choose an order with its exceptional coordinate at one end, and the optional grid at the other if present. Invoke the contour argument anew. At each new node use (8) off its own exceptional sets. On these new exceptions use (9), retaining the original endpoint restriction of probability at most $L^{-1+o(1)}$. This gives
$$
         \sqrt{H_0}\,L^{-1+o(1)} L^{-1/2+o(1)}
                                      L^{-1+o(1)}\|D\|_\infty
$$
plus arbitrarily small variation errors. When there is no middle group only (8) is needed. Summing proves (1). Thus the second order is chosen for a fixed table in the physical probability pairing. No reordering across an already complex gap is required.

For bounded measurable labels the comparisons apply by simultaneous approximation in the actual and product laws at each fixed geometry. Products, opposite time orders and the shifted grids can first be considered at finite compatible placements. The density estimates on ordinary probability fields extend by bounded approximation. At each fixed $d$ all grids and operator words used above are finite before the original ordered limits and the subsequent approximation of the chosen labels. No rate of convergence of the microscopic representatives as $d$ decreases is used.

## Consequence at every length for several sharp regions

Take an arbitrary real joint function $A=f(X_1,\ldots,X_m)$ at a single row, with any fixed finite number of the separated sharp polar groups. No observation grid beyond those groups is assumed. In original units let $L=1+\log(R/d)$, $K=\inf_c\|A-c1\|$, and use $J,\gamma,C_\ell$ of [the adjacent-interval comparison (A)](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides). Then with $\beta=1/1024$,
$$
    \boxed{\displaystyle
      J\le C\big(\gamma+K^2 L^{-2-2\beta}\big),\qquad
      D_A(s,d)\le C(d/s)\big(\gamma+K^2 L^{-2-2\beta}\big)
                       \quad(d\le s\le R).}                     \tag{12}
$$
In particular (AL) holds under $K^2\le C_0 L^{2+\beta}J$ for any fixed $C_0$. The regions may collectively meet every equator. Their mutual clearances are fixed in this assertion.

We give the estimates in units $R=1$. Normalise by dividing by $(\delta+K^2/L^2)^{1/2}$, where $\delta=D_A(0,d)$, excluding the scalar case. Subtract the optimal scalar. Thus $K\le L$ and $\delta\le1$. Fix
$$
      \epsilon=1/8192,\quad b_1=1/256,\quad
            \theta=1/8,\quad \chi=1/32,\quad N=\lceil L^\theta\rceil .
$$
Use $\epsilon$ in (1) and allow constants to depend on the fixed number of groups. Let $\delta_*$ be the product drop using the true separate time marginals. Applying (1) to half the squared change gives
$$
       \delta_* \le \delta+C L^\epsilon\sqrt{\delta_*}
                                      +C L^{-1/2+\epsilon},
          \qquad \delta_*\le C L^{2\epsilon}.                   \tag{13}
$$
For every simultaneous placement moving each group independently by a small fixed amount, the product drop stays the same. Thus (1) also bounds the actual initial drop by $C L^{2\epsilon}$ at all such placements. The same assertions hold for any product-marginal component of the original table, with an increased fixed constant. Indeed integration in each variable against its own law and subtraction of that mean give the usual $2^m$ orthogonal components. Distinct components have zero product-law pairing also between the two times, by integrating a group occurring in only one of them. Each component therefore has product drop bounded by (13) and supremum at most $C_m L$.

### A single grid averaging estimate

Allow $Z$ to be a table of all histories, or of one row, with $\|Z\|_\infty\le C L$ and $\|Z\|_{2,\mu}^2\le C L^{2\epsilon}$. Assume its mean in one specified group, at every fixed choice of the others, is zero. Translate this group only along its polar axis on a regular $N$-point grid of length $w$, with $c L^{-\chi}\le w\le c'$ for a sufficiently small fixed $c'$. Use weights with $\sum|a_k|\le C$ and $\max |a_k|\le C n/N$, where $1\le n\le C' L^{b_1}$. Then
$$
          \mathbb E_\pi\left|\sum_k a_k Z_k\right|^2
                \le C\left(\frac nN L^{2\epsilon}
                   +\sqrt{N/w}\left[\frac nN L^{2\epsilon}
                                             + L^{-1/2+\epsilon}\right]\right).
                                                                    \tag{14}
$$
Here the true expectation uses all those grid copies. To verify this condition in the product law on the other groups. The computations in [the fourth moment estimate preceding (5)](YM4_Polar_Interaction.md#the-average-in-just-one-argument) use only conditional centring, equal individual moments, (3) on at most four positions, and $(1+|\log(w/N)|)/L\le C(n/N)^2$. They give a second moment $C(n/N)L^{2\epsilon}$ and a fourth moment $C(n/N)^2 L^{2+2\epsilon}$ up to negligible inverse powers. Apply (1) to the square of the sum, with $H_0=N/w$. This gives (14). Even after multiplication by $n$ its right side is $O(L^{-2\beta})$ for the stated exponents.

### Passing to the one-group marginals

Fix group $i$ and use the common spatial shift $x=C_i d e_i$ required for (AM) at this group. On the enlarged sharp data $(X_j,(X_j)_x)$ in each group put $Z=f(X)-f(X_x)$. The enlarged groups are polar with adjusted constants. Since all the measurements at equal time are simultaneous sharp multiplications,
$$
                  \mathbb E_\pi Z^2\le C\gamma
$$
by the spectrum bound for $1-U_x$. Its product second moment is at most $C L^{2\epsilon}$ by the one-row version of (13). This remains true after integrating out any subset of the enlarged arguments in the product law. Their actual second moments at all small separate spatial displacements are also bounded by $C L^{2\epsilon}$ by (1).

Let $Z$ stand for any such partially integrated table and let $D$ be the result of averaging one more argument in its separate marginal. The true squared norm of the table after moving that argument by $u$ differs from its original squared norm by at most
$$
                     C |u| L^{2\epsilon}(1+\log L)^2             \tag{15}
$$
on a smaller fixed interval. For the proof, the expectation of the squared table has a holomorphic extension in the displacement to a fixed disc with bound $C L^2$. Use the single-row part of [the motion proof (21)](YM4_Polar_Histories.md#continuing-the-displaced-probabilities), giving spatial velocity only to the specified group. The real bound is $C L^{2\epsilon}$ as above. At each point of a smaller interval use the Taylor polynomial of degree $C'(1+\log L)$ on a fixed neighbourhood. Its error on that real neighbourhood is at most one and the derivative at the centre is exact. The polynomial derivative inequality on a real interval gives (15). The same reasoning bounds the second derivative there by $C L^{2\epsilon}(1+\log L)^4$.

Use the grid of length $w=L^{-\chi}$ with uniform weights. The true squared norm of the average of the moved $Z$'s is bounded by $\mathbb E_\pi Z^2+C L^{-2\beta}$ by (15) and Jensen. The squared distance from that average to $D$ is at most $C L^{-2\beta}$ by (14) applied to $Z-D$. Hence integrating out all the other arguments successively gives the bound $C(\gamma+L^{-2\beta})$ for the squared spatial difference of the $i$th marginal. On this one group the $m_d(H)^{1/2}$ square of that difference is twice its one-group energy square by (AM). Thus each centred single-group component has initial drop and $J$ at most $C(\gamma+L^{-2\beta})$.

### Components involving at least two groups

Take a product component with active indices $I$, $|I|\ge2$. It has mean zero separately in every active variable. Use independent displacements $u_j$ on the short line segments, and denote the column after multiplication by $m_d(H)^{1/2}$ by $z(\mathbf u)$. With $\lambda_0=C'' L^{b_1}$ use a reproducing kernel of degree $n=\lceil C' L^{b_1}\rceil$ separately on each segment, with $C'$ sufficiently large in terms of $C''$. Averaging $z$ in any **one** argument has squared norm at most the right side of (14) times a fixed constant. Indeed apply it to the difference of the table at the two times, with the remaining coordinates fixed at their current placements, then integrate the grid origin. The product second moment bound is (13). Comparability with $m_d$ and the uniform first norm of the reproducing kernel justify this step.

The real Gram pairing between two displaced copies of $z$ vanishes unless at least one coordinate pair is within $C d$, by the same time margins as in [the two-coordinate identity (6)](YM4_Polar_Interaction.md#the-two-displacements-together). In the squared norm of the full average expand the union of these close-pair indicators by inclusion-exclusion. Each term with one constraint allows integration in at least one free argument before taking absolute values. Use the preceding averaged squared norm in that argument and the integral norm bounds on the others. The cost of the constrained pair is $Cdn$. Terms with at least two constraints together cost at most $C_m(dn)^2 L^{2\epsilon}$ by (13) at all placements. Thus the squared norm of the full average is $O(d L^{-2\beta})$. Reproduce on energies below $\lambda_0$ by the separate analytic vector estimates exactly as in (9) of the two-coordinate proof. The fixed number of replacements costs only a constant, and the Taylor error after division by $\sqrt d$ is smaller than every inverse power of $L$. This proves for each interaction
$$
          d^{-1}\|1_{[0,\lambda_0]}(H) z(\mathbf0)\|^2
                                                 \le C L^{-2\beta}. \tag{16}
$$
For $r\ge L^{-b_1}$ the original $C_r$ restricted to these energies now costs $C(\gamma+L^{-2\beta})$ by (16) and the one-group bounds. Its remaining tail costs $C e^{-c C''}J$ by (B). Choose $C''$ large enough to absorb this in the maximum.

### The shorter lengths

In this range use the original table and move all groups with the same scalar parameter along their separate axes. The initial drop as a function of that parameter has real bound $C L^{2\epsilon}$ by (13), and fixed-disc bound $C L^2$ by the two-time scalar statement in (21) of the polar history calculation. The second derivative bound after (15), positivity and the symmetric difference therefore give
$$
       \|m_d(H)^{1/2} A(u)1\|^2
           \le C\big(\delta+ u^2 L^{2\epsilon}(1+\log L)^4\big).
$$
For $r<L^{-b_1}$ reproduce on energy $[0,\lambda]$, $\lambda\ge1/r$, using degree $\lceil C\lambda\rceil$ on the common displacement. The real Gram vanishes outside $|u-u'|\le C_*d$. The first and second kernel moments in [the proof of (22)](YM4_Polar_Histories.md#reproduction-on-the-displacement-interval) give the bound
$$
   \int_{0<E\le\lambda}(1-e^{-dE})\,d\mu_{A1}
        \le C d\big(\lambda\delta+
            \lambda^{-1}L^{2\epsilon}(1+\log L)^4\big)
                  + C d\lambda L^2 e^{-c\lambda} .
$$
Use this at $1/r$ and its dyadic multiples with exponential decay to obtain $C_r\le C(\delta+L^{-2\beta})$. Indeed the multiplier of $C_r$ is bounded by $(r/d)e^{-rE}(1-e^{-dE})$ and $r^2 L^{2\epsilon}(1+\log L)^4\le C L^{-2\beta}$.

Taking the maximum and undoing the normalisation gives $J\le C(\delta+K^2 L^{-2-2\beta})$. Use $\delta\le C\sqrt{\gamma J}$ and (B) of the adjacent-interval comparison to get (12). The full assertion for the measured join follows by the same bounded sharp approximations as there. For bounded $L$ the elementary spectral inequality suffices with an increased constant.
