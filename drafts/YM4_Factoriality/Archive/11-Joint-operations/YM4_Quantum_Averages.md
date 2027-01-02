# Averaging one group of noncommuting Wilson operations

In the [separated polar geometry](YM4_Quantum_Histories.md), take a fixed finite number of groups. Write $L=1+\log(R/d)$ and use the two-interval energies $J,\gamma$ of [the selected Wilson current calculation](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides). The result of this calculation is
$$
  J\le C(\gamma+K^2 L^{-2-2\beta}),\qquad
  D_A(s,d)\le C(d/s)(\gamma+K^2 L^{-2-2\beta}),\qquad
  \beta=2^{-20},                                                 \tag{1}
$$
where $A=A^*$ is in the join, $K=\inf_c\|A-c1\|$, $d\le s\le R$. The algebras can all be noncommutative. The finite-section inputs in [the interval proof](../10-Time-faces/YM4_Selected_Intervals.md) allow the full algebras in every group. For groups with compact representatives the [last section](#proof-on-compact-representatives-without-any-closure-under-real-time-evolution) proves (1) directly from the two-insertion Wilson estimate. In that version no real-time evolution of a microscopic representative is assumed compactly supported.

In particular (AL) holds on the separated joins with
$$
      \omega(|A-\omega(A)|^4)
                    \le C_0 L^\beta\,\omega(|A-\omega(A)|^2)^2.  \tag{2}
$$
Use [the clipping proof](YM4_Vacuum_Tails.md) at exponent $2+2\beta$, followed by (B) there. The exponent strictly larger than two in (1) is relevant to this conclusion. The spatial gaps can decrease as in [equation (9)](YM4_Quantum_Histories.md#vanishing-angular-gaps-and-arbitrarily-many-patches). This does not address the full connected region or arbitrary rare outcomes.

## Conventions and thermal estimates

Set $R=1$, and call a sufficiently small fixed fraction of the intergroup clearance $g$, decreased further for spare margins as needed. Thus $g^{-5}=o(\log L)$ and $g^{-1}=L^{o(1)}$. A cost $L^{o(1)}$ means at most $C_\eta L^\eta$ for every $\eta>0$ after fixing the other parameters. Constants may depend on the number of groups. A polar region of thickness $D=O(\sqrt d)$ is allowed in place of each original region. Its logarithm is comparable to $L$ using the full enlarged thickness. We also allow displacements of the original polar regions by short axial distances, using each displaced origin as the base for subsequent applications. Each single group apart from auxiliary grids still satisfies the same commutation estimate (AM), by covariance. Regions incorporating a common real spatial shift of size $O(d)$ or real time shift of size at most $\sqrt d$ are included by increasing $D$. All thermal approximations in the proof use the **one-letter** estimate (1) of the interval proof on the common larger cone. In particular for results on compactly represented algebras without that estimate one must have the analogous single-letter estimates for the joins of copies being used. We do not assume these joins are compactly represented merely because the individual time placements are.

A heat sandwich at length $s$ has approximants of rank $\exp(C E^{5/6})$ and nuclear error $\exp(C E^{5/6}-csE)$ for sufficiently large $E\ge C's^{-6}$, by the dyadic summation in that proof. On a vacuum column the same bound holds with orthogonal range projections. For $s$ in any fixed positive fractional interval of $g$, choose $E=C_M s^{-1}\log L$ to obtain rank $L^{o(1)}$ with error $L^{-M}$ for any prescribed $M$. Normal multiplication on the separated groups is the faithful spatial product by [the split argument](YM4_Sharp_Slices.md#a-normal-product-with-a-time-margin). This also gives the ordinary tensor norm and normal product vacuum $\omega_*$. We first use finite Hermitian tensors, with strong approximation at the end. Spatial displacements moving each group by its own velocity along its axis preserve the tensor norm. The [separate displacement proof](YM4_Polar_Operations.md#displacements-of-joint-kernels) gives holomorphic discs of size $c g$ with bound $\exp(C g^{-5})$ times the tensor norm for the vacuum scalar and for the column with an initial heat at least $c' g$. Here $c$ can be decreased depending on $c'$. Use any bounded list of the velocities, including zero. This application needs only the single-row part of that proof.

### A column estimate with an arbitrary auxiliary Hilbert space

Let $\mathcal Y$ be one polar group with axis $e$. Let $W$ be a tensor with coefficients on an arbitrary Hilbert space $\mathcal K$ acting on $\mathcal K\otimes\mathcal H$, with zero slice against $\omega$ on $\mathcal Y$. For $x\in\mathcal K$ and $L^{-1/8}\le t\le1$,
$$
 \|(1\otimes T_t) W(x\otimes\Omega)\|
  \le C\sqrt{(1+|\log t|)/L}\,\|W(x\otimes\Omega)\|
                             +C_M L^{-M}\|W\|\|x\| .             \tag{3}
$$
There is no transpose or size cost on $\mathcal K$.

For a centred $Y\in\mathcal Y$ put $y=Y\Omega$ and $y'=Y^*\Omega$. From [the two-order bounds (2)–(4)](YM4_Polar_Orders.md#a-one-sided-estimate-in-a-polar-region), on each band through $D^{-1/32}$ and at the bottom the squared mass of $y$ is at most $C(\|y\|^2+D^{1/2}\|y'\|^2)/L$, including the rapidly decreasing error there. Summation with the heat and the exponentially small remainder above that range give the one-sided bound with an additional $C D^{1/8}\|y'\|$ in norm. Write $\Delta$ for the squared modulus of the closed adjoint map on centred columns, and $\Pi=1_{\{\Delta\le D^{-1/16}\}}$. On the range of $\Pi$ the heat has Hilbert norm at most $C\sqrt{(1+|\log t|)/L}$ by graph closure. Also $\|(1-\Pi)y\|\le D^{1/32}\|Y\|$.

Let $P$ be a range projection for the heat-column map on the operator ball at energy $E=C_M(t^{-6}+t^{-1}\log L)$. The rank is $\exp(o(L))$ uniformly down to $L^{-1/8}$ and the nuclear error can be made $L^{-M}$. Split the centred map into
$$
         P T_t\Pi y,\qquad P T_t(1-\Pi)y,\qquad(1-P)T_t y.
$$
The middle term has nuclear norm at most the rank times $D^{1/32}$, smaller than every inverse power. The first term acts directly on the Hilbert column. The two nuclear remainders amplify on a tensor by slicing each scalar coefficient on $\mathcal Y$, with cost at most its dual norm times $\|W\|$. This proves (3), including arbitrary auxiliary representations of the other groups.

### Moving just one copy in time

We give the interpolation detail used twice below. Two groups in the **same** polar family have guaranteed real time commutation over an interval of length $c b$ from their axial spacing $b$. They may each have additional matrix coefficients on the same arbitrary Hilbert space. Keep those coefficients in their indicated order. For
$$
   F(t)=\langle x\otimes\xi,\,
       ((\mathrm{id}\otimes\alpha_t)W_i)\, W_j
                                  (y\otimes\Omega)\rangle
$$
suppose $\|x\|,\|y\|\le1$, $\xi=T_{a}u$, $\|u\|\le1$, where $a$ is at least a small fixed fraction of $g$, or $\xi=\Omega$. Take $b$ small enough compared with $a$ in the first case. Divide the $W$'s by their norm bounds for now. There is an analytic disc at zero of radius $c' b$ with cost $\exp(C b^{-5})$, real diameter bound one. On the lower imaginary radius its values are
$$
    F(-ir)=\langle x\otimes T_{a-r}u,\
                       W_i(1\otimes T_r) W_j(y\otimes\Omega)\rangle .
                                                                    \tag{4}
$$
With the vacuum on the left omit the heat change.

Indeed the lower half-disc uses the order displayed in (4). The upper half uses commutation on the real diameter to put the $\mathcal Y$ entries of $W_i$ to the right. The matrix coefficients are **not** commuted. For an elementary pair the factors at the top are the original matrix coefficient product and $\langle\xi,Y_j U(z)Y_i\Omega\rangle$. Use the nuclear expansion of the heated $Y_i$ column, with heat $\operatorname{Im}z$. For each coefficient slice $W_i$ in the original matrix product, and contract the vector entry against $W_j$ and $\xi$. This costs $\exp(C(\operatorname{Im} z)^{-5})$, independently of dimensions. At fixed finite tensor length the ordinary boundary values glue by Morera. The [disc estimate (2)](../../../YM4_Nuclearity.md#a-bound-across-a-diameter) gives the asserted interior bound. No orientation of a partially transposed operator has been estimated in operator norm.

For fixed $p$ the value $F(0)$ can be recovered from the $p$ values $F(-i l r)$, $1\le l\le p$, by interpolation with bounded coefficient cost depending only on $p$, with error
$$
                    C_{p,M}\big(r b^{-1}(b^{-5}+\log L)^2\big)^p+O_M(L^{-M})                \tag{5}
$$
when $r b^{-1}(b^{-5}+\log L)^2$ tends to zero by a fixed power of $L$. For spacings decreasing as a fixed inverse power of $L$ the expression inside the parentheses is $O(r b^{-11})$. For the proof approximate by the Taylor polynomial on a smaller real diameter of fixed relative length with degree $m=C_M(1+b^{-5}+\log L)$. Its error on a fixed smaller disc is at most $L^{-M}$ and its real supremum at most two. Iteration of the polynomial derivative bound on the interval gives $j$th derivative at zero at most $2(C m^2/b)^j$. Summing the subsequent Taylor series at the prescribed points proves the interpolation assertion when $r m^2/b=o(1)$. In particular arbitrary inverse-power accuracy is available at the two pairs of exponents
$$
 \begin{array}{c|c}
        b\ \text{at least a constant times} &r\\ \hline
                g L^{-1/4096} & L^{-1/256}\\
                  L^{-5/512} & L^{-1/8}.
 \end{array}                                                     \tag{6}
$$
Both inequalities of exponents are strict. The constants in (4) allow each of the fixed multiples of $r$.

## Two spatial averages

We use two versions of concentration. The mixed vector estimate below is for one polar group. The second estimate will allow a simultaneous translation of several polar groups in different directions.

### Occupation estimates with a short initial grid

For a single polar group put at most $L^{1/128}$ copies on a short regular grid of step at least $c L^{-1/64}$. Let $P$ be any projection in the **entire join** of these copies. Translate the configuration as a whole on a second grid, with $N=\lfloor L^{7/8}\rfloor$ points over a length comparable to $L^{-1/32}$, and denote the resulting projections by $P_i$. For each fixed $M$,
$$
   \omega\!\left(1_{\{N^{-1}\sum P_i>
                              16\omega(P)+L^{-13/16}\}}\right)
                                      \le C_M L^{-M}.            \tag{7}
$$
The statement includes a single original position. Constants are uniform for rigid displacements of the initial grid within the available margins.

Indeed the second grid is shorter than the minimum first spacing by a vanishing factor. For its step $b'$ any disjoint subsets of its copies commute with time margin $c' b'$. The exceptional intervals in [the band proof (2)–(4)](YM4_Polar_Concentration.md#energy-bands-for-a-subset-of-the-grid) are translated by the differences of the first-grid positions. There are at most $L^{2/128}$ such offsets, and for any segment of length $r$ the count of second-grid differences per offset is $O(1+r/b')$ when counting intervals of radius $O(t)$ at $t\le r/10$. Thus the covariance coefficient in (1) of that proof is at most $C L^{2/128}/(b'L)=O(L^{-5/64})$. The bottom energy estimate still uses a common bounded spatial enclosure. The same bounds hold after enlarging the tube thickness by any fixed positive power of $D$.

Use the random halves of [the occupation proof](YM4_Polar_Concentration.md#occupation-of-a-rare-outcome). With $\lceil\sqrt{\log L}\rceil+C_M$ stages the smallest retained subset size times $L^{-13/16}$ still dominates the square of the number of stages. Thus the conditional probability of two successful halves at the next, slightly lower threshold is at least $1/2$ on the event being split. The maximal probability on such a subset is at most $1/8$ initially by the expectation. The recursion $q_j\le2(q_{j+1}^2+C L^{-5/64}q_{j+1})$ first squares until it reaches the covariance coefficient and then gives every prescribed power. This proves (7).

We will need the following transfer of (7). Let $\xi=T_s u$ with $\|u\|\le1$, $s$ in a fixed positive fractional interval of $g$, and $u$ a sum of products from other groups separated from the full shifted grid, with positive intervening heats and total coefficient cost at most $L^C$. Allow uniform shortening of the first heat by at most half. The sums of the heat lengths are at most a sufficiently small fraction of the real spacelike clearance. For any positive contraction $B$ in the original grid join,
$$
       \langle\xi,B\xi\rangle
            \le C'\big(\omega(B)+L^{-13/16}\big)+C_M L^{-M}.     \tag{8}
$$
For a projection, use the exceptional projection in (7). On the real diameter in the common parameter of the heats it commutes with every factor of each input product. The vacuum exceptional probability gives a bound on the norm after that projection, and harmonic measure transfers a fixed power to the imaginary point, as in [the intermediate-group proof (5)](YM4_Quantum_Histories.md#at-an-intermediate-group). Take the original power large enough to absorb the polynomial coefficient cost. The main term uses the norm of the sum. This bounds the expectation averaged over the second grid. For the value at the original position take the same grid scaled by the fixed positive integer factors $1,\dots,p$ about zero. The expectation is analytic in the axial displacement on a disc of radius $c s$ with bound one by moving the translations onto the two heated vectors. The linear combination of grid averages that evaluates the Taylor polynomial of degree $p-1$ at zero has bounded cost depending on $p$ only. Indeed in each degree $j$ the average scales by the $j$th power of the integer factor. Its error is $O_p((C_p L^{-1/32}/s)^p)$, arbitrarily small by choice of $p$. This proves (8) for projections, then for positive contractions by integration. The constants in the first term may depend on the requested error order.

### An incoming vector prepared outside one polar group

For $W$ as in (3), $\|W\|\le1$, $\|x\|\le1$, and $\xi$ as in (8) prepared outside this group,
$$
           \|(1\otimes T_r)W(x\otimes\xi)\|
                  \le C L^{-1/1024},\qquad
                      L^{-1/256}\le r\le1 .                     \tag{9}
$$
This bound uses the zero slice in $\mathcal Y$ and is uniform in the auxiliary coefficients. To verify it place $N_2=\lfloor L^{1/512}\rfloor$ translates of $W$ along the axis on a grid of length comparable to $L^{-1/128}$. Write $\bar W$ for their average. Then
$$
       \|\bar W(x\otimes\Omega)\|^2
                \le N_2^{-1}+C\sqrt{(1+\log L)/L}+O(L^{-2}).
$$
For unequal positions use (4)–(6) on $W_i^*,W_j$, with $\xi=\Omega$. At each interpolating height use (3) on $W_j$ with the original $x$. The pairing is bounded by the displayed square-root term. Diagonal pairs cost one. The scalar positive contraction
$$
       (\langle x|\otimes1)\bar W^*\bar W(|x\rangle\otimes1)
$$
belongs to the grid join. The step of this grid is comparable to $L^{-5/512}$, larger than the minimum in (7). Apply (8). This gives $\|\bar W(x\otimes\xi)\|^2\le C L^{-1/512}$. Apply the same argument at a bounded number of fixed integer dilations of this grid. Now reproduce the original value of
$$
           (1\otimes T_r)((\mathrm{id}\otimes\tau_{u e})W)
                                                   (x\otimes\xi)
$$
by these averages, where $\tau$ denotes spatial translation. Its analytic radius is at least $c\min(r,s)$ by the two outer heat margins, and the bound there is one. The ratio of grid length to this radius is $O(L^{-1/256})$. The same fixed degree argument as for (8) completes (9). This estimate avoids any claim of a bound on the whole heated operator for arbitrary incoming unit vectors.

## Centred columns on a join

The following facts use only a single time on the joins. In the first, allow a grid as in (7) within every group. The product state keeps each **whole grid** intact. Then
$$
 |\omega(F)-\omega_*(F)|
       \le L^{-1+1/64+o(1)}\|F\Omega_*\|
                                +L^{-2.20+o(1)}\|F\| .          \tag{10}
$$
In the second, use one position per group, of thickness $D$ as above. For $s$ in any sufficiently small fixed positive fractional interval of $g$, every scalar coordinate of $T_s(F-\omega(F))\Omega$ against a unit vector has a representation
$$
      \langle v,F\Omega_*\rangle+e(F),\qquad
       \|v\|\le L^{-1/2+o(1)},\qquad
       \|e\|\le L^{-3/2+o(1)}.                                 \tag{11}
$$
The coefficient may be conjugated as appropriate. For a functional linear in $F$ obtained from $T_s(F^*-\omega(F^*))\Omega$ by pairing in the first entry, the representation is still on $F\Omega_*$. Also, in (10) without grids one can use exponents $-1$ and $-5/2$ up to $o(1)$.

Here are details of the estimates, in the notation of [the finite-dimensional comparison proof (3)–(7)](YM4_Quantum_Histories.md#the-product-state-comparison). At a vacuum end with a grid the single-row one-sided estimate holds with $L^{-1/2+1/128+o(1)}$ and remainder smaller than every inverse power on the operator ball. Indeed the ordinary forward and reverse column correlations agree up to conjugation off at most $L^{2/128}$ intervals of width $O(D)$. Smoothing on the axis at width $\sqrt D$ costs $O(L^{2/128}\sqrt D)$ in the squared norm comparison. In the band calculation the same number of intervals multiplies the squared norm bound. A heat of order $g$ then costs only $L^{o(1)}$. This proves the endpoint estimate in both orientations on the forward column. In a middle slot use (8) applied to the square, giving cost $L^{o(1)}$ on the forward column and $L^{-13/32+o(1)}$ in operator dual norm by graph extension.

For (11) there is just one vacuum end. To see that the same order-selection proof applies, keep the vector at the other end fixed with its heat $s$. Expand each active subset about the individual means. In any prescribed order separate the successive times by the common real parameter $t$, starting the first time at zero. The vacuum on the right permits the ordered expression with $U(t)$ between successive slots. The opposite order has reversed gaps and an additional time at the heated end bounded in magnitude by $m|t|$, with $m$ the number of groups. Choose the disc of radius $c_m s$ retaining at least half the outside heat. Equality on its real diameter follows by separated commutation. The nuclear bounds give the holomorphic norm estimate on a smaller disc by the same crossing bound as for (4). It holds on the original tensor list by slicing, and on arbitrary simple inputs. Thus the one-order Chebyshev extrapolation to positive consecutive heats and the finite suffix projections of the cited proof apply. Their ranks and coefficient losses are $L^{o(1)}$. The first heated slot is treated by the **middle** bound, since the incoming unit vector comes from the projected suffix. The outer vector need not be generated in a separated region.

There is a detail for the adjoint in (11). At each middle slot separately replace $Y^*$ between its two spare heats by its spatial average at width $\sqrt D$ on its axis. The operator error after the two heats is at most $C\sqrt D\,g^{-1}\|Y\|$ by the spectrum bound. Its squared column norm is at most $\|Y\Omega\|^2+C\sqrt D\|Y\|^2$ by commuting two copies outside the interval of length $O(D)$ in the difference of the two positions. Apply the incoming-vector estimate of the cited proof with this wider polar group to the square of this replacement. The width change keeps its logarithm comparable to $L$. This gives $L^{o(1)}$ on the original forward column and $L^{-1/2+o(1)}$ on the operator norm, in either orientation. The same $L^{-1/2+o(1)}$ remainder in the absence of grids follows directly by the occupation proof on a single grid of $L^{1-o(1)}$ positions and length comparable to $g$. At a vacuum end use the ordinary two-order estimate. All these replacements serve only to estimate the scalar coordinates on the projected suffixes.

For precision about the selection of orders, take the finite spans of the resulting scalar functionals in all slots, with the two norms $p$ and $q$ from (7) of the comparison proof. The large penalty in $q$ may be taken as $L^{10}$ here. For (10) with grids the threshold is $L^{13/32}$, and otherwise $\sqrt L$. In each slot project onto the low axes after comparing both norms with Euclidean norms to within the dimension. The complementary projection gains the reciprocal threshold in $p$ on a $q$-bounded input, and itself preserves both norms up to $L^{o(1)}$. It thus gains the reciprocal threshold on every middle functional by the preceding decomposition. The interchange of the finite approximants in different orders after projection is valid by the unit-basis argument in the cited proof. There are no unsliced slots. In particular with two or fewer complementary projections in the scalar calculation assign those slots to the two ends. The Hilbert terms give the two endpoint costs times the product column norm. With at least three complements the original dual-norm estimate gains three reciprocal thresholds in addition to the two endpoint costs. For the grid the exponent is $-1+1/64-39/32<-2.20$. For (11) use the sole vacuum end for one complement, and with at least two complements gain both reciprocal thresholds in addition to that end. The all-mean part and the one-active terms in (10) are exact. In (11) the one-active terms have the ordinary vacuum end bound. The subtraction of the actual mean in place of the product mean in (11) uses (10) without grids. These arguments give the inequalities for every input and hence (11) by Hahn–Banach on the graph. In particular (11) has the **product** vacuum on the right; its error term is needed even on a join of only two groups.

### A centred bounded operation applied after a small heat

Let $\mathcal X$ be one group and let $\mathcal Y$ be a join of other groups, still separated as above. For $Z\in\mathcal X$ with $\|Z\|\le C L^{1+\beta}$, $Y\in\mathcal Y$ with $\|Y\|\le1$, $\omega(Y)=0$, one has
$$
             \|Z T_s Y\Omega\|
               \le C L^{-1/1024}
                      \max(\|Z\Omega\|,L^{-1/1024}) .             \tag{12}
$$
Here $s$ is between fixed positive multiples of $g$, with the upper multiple sufficiently small as specified below. This is a different estimate from (9).

First take $Y$ Hermitian. Translate each of its groups along its own axis by the same parameter. On a grid of $N_0=\lfloor L^{1/128}\rfloor$ positions in an interval of length comparable to $L^{-1/128}$ the resulting $Y_j$ commute in pairs. In the product vacuum the probability that their mean differs from $\omega_*(Y)$ by more than $L^{-1/512}$ is smaller than any fixed inverse power. Indeed the covariance estimate (1) of the concentration proof holds for disjoint subsets in the product theory with step $b_0\asymp L^{-1/64}$. Use the sum of the individual axial momenta and the sum Hamiltonian. The full groups commute at all required displacements because they commute in each tensor factor, and ordinary common translations give the bottom bound. The same displacement count then gives coefficient $C/(b_0L)$. On any subset of size $l$ the variance of its centred mean is at most $C(l^{-1}+(b_0 L)^{-1})$. For a fixed number $k$ of random halvings this gives a power-small starting probability at half the indicated threshold by Chebyshev, since $L^{2/512}/N_0\to0$. Lower the threshold by $1/(2k)$ of its original value at each halving. Conditional variance of either half mean is $O(1/l)$ by sampling without replacement on the realised bounded entries. The same recurrence as for (7) applies to the positive and negative deviations separately. Increasing the fixed $k$ gives every power.

Use (10) on the exceptional projection in the full grid join. Its actual probability is at most $C L^{-2.16}$. Also $|\omega_*(Y)|\le L^{-1+o(1)}$ by (10) without grids. Consequently on the real time interval of commutation with $Z$,
$$
    \left\|Z U(t)\frac1{N_0}\sum_j Y_j\Omega\right\|
       \le C L^{-1/512}\|Z\Omega\|+C L^{-1.08}\|Z\| .
$$
In fact on the good spectral subspace the translated mean has the stated small norm, and on the complement use the probability bound. The upper half-plane costs at most $\|Z\|$. Choose the upper multiple of $g$ for $s$ so that the harmonic measure of the real interval at $is$ is at least $1-2^{-15}$. The two-constants bound gives the right side of (12) for the average, with room in the exponents. Undo the average by the fixed integer dilations used for (8), now using the separate-motion analytic column estimate with heat $s$. The disc has radius comparable to $s$ with cost $L^{o(1)}\|Z\|$ and the grid length is $O(L^{-1/128})$. Thus the reproduction error is smaller than any desired inverse power. The two Hermitian parts prove (12) in general.

## Comparing one marginal and averaging the interacting part

We use two consequences on a single time. In the rest of the proof $W=W^*$, $\|W\|\le K_0=C L^{1+\beta}$ and $M=\|W\Omega_*\|$. Write $\mathcal X,\mathcal Y$ in the order needed at each application. All assertions are for the physical vacuum and the product of the individual group vacua, before any spectral decomposition of the total energy.

Here is the common finite-rank construction used for a pair of separated algebras. Take their vacuum pairing with both means subtracted, moving one common time. At real times less than the clearance the two orders agree. At positive imaginary times in one order, factor the heat into halves and use the heated column map of either end on the adjoint, the other on the ordinary entry. The same holds for the other order. The nuclear estimate at one end and the slice norm on the other give cost $\exp(C|\operatorname{Im}t|^{-5})$ on the unit ball of their minimal tensor product, hence $\exp(C g^{-5})$ on a smaller disc. At zero one can therefore use either prescribed order, with a linear combination of positive heats between fixed small multiples of $g$ at cost $L^{o(1)}$ and error $L^{-M'}$ for any desired fixed $M'$. Use the Chebyshev argument in the [specified-order estimate](YM4_Quantum_Histories.md#approximating-in-a-specified-order), choosing the whole interpolation interval as small in units of $g$ as (12) requires. The number of terms is $O(1+\log L)$.

On the first half-heat, let $F$ be the centred column map, linear on the ordinary input or on its adjoint with conjugation understood. At any retained heat we may use an orthonormal expansion of its output to nuclear error $L^{-M'}$ with these properties:
* There are $L^{o(1)}$ unit directions $v_l$ and scalar coordinates $\ell_l$ obtained by the actual orthogonal projection of $F$.
* For each direction there is a number $\sigma_l\ge L^{-C_{M'}}$ with $\|\ell_l\|\le L^{o(1)}\sigma_l$, and $v_l$ itself is $F$ of an input of norm at most $L^{o(1)}/\sigma_l$.

Indeed approximate $F$ by its images on a lift of a unit basis with norm-one coordinates of the quotient by a finite-rank approximant kernel, as for (6) of the comparison proof. This costs only the rank factor on the nuclear error. Take the singular values of the matrix of those actual images and retain its left unit vectors above cutoff $L^{-C_{M'}}$, using a still smaller preliminary nuclear error. The inverse singular values give the representation cost by Cauchy–Schwarz with the square root of the rank. The omitted column norms and the coordinate norms in the approximant have the stated estimates by the same matrix calculation. Projecting the original map onto this left space preserves the nuclear error estimate and gives the claimed coordinates. Every contracted nuclear error below is bounded on the actual tensor by the product norms indicated, since at each position the slice is a bounded scalar functional. In particular, on a product of two tensors the same statement follows by slicing the **whole product**.

### A marginal estimate without a measurement partition

Let $\mathcal X$ be one group and $\mathcal Y$ the join of the remaining ones. Put $Z=(\mathrm{id}\otimes\omega_{\mathcal Y,*})W$ with the all-product state on the remaining groups. If $M\le L^{\beta+o(1)}$, then
$$
            \|Z\Omega\|\le C\|W\Omega\|+O(L^{-1/8192}).         \tag{13}
$$
One change of scalar state must be tracked here. Put $Z_0=(\mathrm{id}\otimes\omega_{\mathcal Y})W$ with the true state of the remaining join. By (10) without grids on $\mathcal Y$ and graph extension of that estimate,
$$
             \|(Z-Z_0)\Omega\|
                    \le L^{-1+o(1)}M+L^{-5/2+o(1)}K_0 .
$$
Indeed the Hilbert functional slices the product column directly. This remains true with no other groups or just one, when the difference vanishes.

Evaluate $\omega(Z W)$ by the preceding two-algebra comparison with the $\mathcal Y$ entry first. The product of the two marginal states gives $\omega_{\mathcal X}(Z Z_0)$. For the difference use the orthonormal expansion on the $\mathcal Y$ half-heat. Put $W_l=(\mathrm{id}\otimes\ell_l)W$ in $\mathcal X$, with the scalar coordinate linear on the original entry. Each term is a pairing of $T_s v_l$ with $Z W_l\Omega$, where $s$ is the spare half-heat. The scalar mean of $Z W_l$ pairs to zero by centring of $v_l$. By (11),
$$
      \|W_l\Omega\|\le L^{-1/2+o(1)}M+L^{-3/2+o(1)}K_0,\qquad
                    \|W_l\|\le L^{o(1)}\sigma_l K_0.             \tag{14}
$$
If $\sigma_l<L^{-1/2-1/4096}$, apply the one-sided heat estimate of the polar group $\mathcal X$ to the adjoint column of $Z W_l$. The result costs
$$
              L^{-1/2+o(1)}\|W_l\|\|Z\Omega\|+O(L^{-10}).
$$
Here the power of $D$ in the original one-sided error absorbs the two operator bounds. Otherwise $v_l$ comes from a centred operation of norm at most $L^{1/2+1/4096+o(1)}$ in $\mathcal Y$. Move $Z$ to this vector and apply (12), using both halves of the heat. The cost is at most
$$
     L^{1/2+1/4096-1/1024+o(1)}
          \max(\|Z\Omega\|,L^{-1/1024})\,\|W_l\Omega\|.
$$
In both cases (14), the rank and coefficient bounds give total error at most
$L^{-1/4096+\beta+o(1)}\max(\|Z\Omega\|,L^{-1/1024})+O(L^{-10})$.
The scalar $\omega(Z W)$ has modulus at most $\|Z\Omega\|\|W\Omega\|$. Comparing with $\omega(Z^2)$ using the bound for $Z_0$ proves (13), by division above $L^{-1/1024}$ and the direct bound below it.

### Two distinct positions of the same centred group

Now let $\mathcal Y$ be a single group and $\mathcal X$ the remaining join. Assume
$$
                  (\mathrm{id}\otimes\omega_{\mathcal Y})W=0.
$$
Translate $\mathcal Y$ independently along its axis, holding $\mathcal X$ fixed. For two such placements $i,j$ with axial spacing at least $c g L^{-1/4096}$ and within a sufficiently small fixed fraction of $g$, we have
$$
 \begin{split}
    |\omega(W_i W_j)|\ \le\
      &L^{-1/2+o(1)}(M+L^{-1+o(1)}K_0)^2\\
      &+L^{-1-1/1024+o(1)} K_0 M
                       +L^{-2-1/1024+o(1)} K_0^2+O(L^{-10}).
 \end{split}                                                     \tag{15}
$$
We give the proof including the matrix coefficients, since the estimate does not follow by using a fourth moment of the individual entries.

First work on the product of the true $\mathcal X$ vacuum and the $\mathcal Y$ vacuum. There the norm of $W_i$ on the vacuum vector is at most $C(M+L^{-1+o(1)}K_0)$ by (10) without grids on the $\mathcal X$ slice of $W_i^2$. The product column of that slice has norm at most $K_0 M$ by contraction of the vacuum slice on columns. Use (4)–(6) at $r=L^{-1/256}$ for the pair on this product space. In (4) the right vector after the heat has the gain (3), with vacuum on the auxiliary side, and the left vector has the same original norm bound. This gives the first term of (15).

For the difference from that product work now in the **actual** representation. Apply the two-algebra comparison with $\mathcal X$ first and the joint algebra of the two $\mathcal Y$ copies second. Expand the heated adjoint column of $\mathcal X$ as above. For each coefficient apply (11) on $\mathcal X$. The Hilbert part gives the scalar
$$
     \langle x\otimes \xi,\,
                W_i W_j (\Omega_{\mathcal X,*}\otimes\Omega)\rangle ,
       \qquad \|x\|\le L^{-1/2+o(1)},\qquad \xi=T_s v_l ,
$$
using the product representation on $\mathcal X$ and the true $\mathcal Y$ representation on the second factor. The subtraction of the mean at $\mathcal Y$ can be omitted since $\xi$ is centred. The error part is the same type of scalar with a representation of $\mathcal X$ on an auxiliary space and arbitrary endpoint vectors $x,y$ of norms with product at most $L^{-3/2+o(1)}$. This is the vector representation of a bounded functional on a $C^*$-algebra, obtained from its polar decomposition. The products of the $\mathcal X$ entries retain their original order in both cases.

Apply (4)–(6) once more, now to these two expressions at $r=L^{-1/256}$. In the Hilbert part (3) bounds the vector on the right in (4) by $L^{-1/2+o(1)}M+O(L^{-20})$, using half the internal heat and increasing the error power. In the error part the bound is $L^{-1/2+o(1)} K_0\|y\|+O(L^{-20})\|y\|$. The left vector in either case after the other half of the internal heat costs at most
$$
                         C L^{-1/1024} K_0\|x\|
$$
by (9) for $W_i^*$, taking the internal heat there to be at least a fixed fraction of $L^{-1/256}$. Fixed factors in the lower bound of (9) have no effect on its proof. Indeed $v_l$ was constructed from a polynomially bounded operation in $\mathcal X$ followed by a half-heat, so shortening the spare heat by $O(r)$ is allowed in (8)–(9). The $\mathcal Y$ copies have the required clearance from that whole other join. The interpolation error (5) can be taken smaller than $L^{-20}$ before the two operator factors. The finite number of nodes in (5), the $L^{o(1)}$ rank and the extrapolation cost now give the last two terms of (15). This works even if the entries of the auxiliary matrices in two copies fail to commute with one another.

## Initial drops and the final estimate

It suffices to show $J\le C$ after scalar subtraction and scaling to $\delta=D_A(0,d)\le1$, $\|A\|\le C L^{1+\beta}$. We use $K_0=C_m L^{1+\beta}$ throughout, allowing for centring all the components. Use $U(t)=e^{itH}$ and the original, common time changes. For every Hermitian $B$,
$$
      2\delta_d(B)=\int_{\mathbb R}
            \|(B-\alpha_t B)\Omega\|^2\,\frac{d\,dt}{\pi(t^2+d^2)} .
                                                                    \tag{16}
$$
This is the Fourier transform of the Cauchy density. In the product representation use the common translation of all tensor factors. At $|t|>\sqrt d$ the total cost in (16) is at most $C\sqrt d\,K_0^2$ for the observables used here. At other times the two copies still fit in each enlarged polar group of thickness $D$.

By (10) without grids on $(A-\alpha_t A)^2$ the difference of the two squared column norms costs at most $L^{-1+o(1)} K_0 M_t+L^{-5/2+o(1)} K_0^2$, with $M_t$ the product norm of the difference column. Integrate (16) and use Cauchy–Schwarz. It follows that
$$
                   \delta_*(A)\le C(\delta+L^{-2+o(1)}K_0^2)
                                      \le L^{2\beta+o(1)}.       \tag{17}
$$
Expand into constant, individual marginals and interactions by taking the mean or its complement in each factor. The drops add orthogonally in the product theory. Each component therefore satisfies (17), with no change under independent spatial placements of the groups, since the separate translations commute with the sum Hamiltonian. Applying the same comparison in the other direction shows that the **actual** initial drop at all those placements is at most $L^{2\beta+o(1)}$, also for the entire original operation.

For an individual marginal $A_i$ take a common spatial shift $x=C_i d e_i$ in the axis of this group large enough for (AM) with the original thickness. Put $W=A-\tau_x A$. By the cone bound $\|W\Omega\|\le C\sqrt\gamma$. The small spatial enlargements are allowed in (13), and $M\le L^{\beta+o(1)}$ follows from (17) by the same spectral bound in the product theory. Thus
$$
             \|(A_i-\tau_x A_i)\Omega\|
                         \le C\sqrt\gamma+O(L^{-1/8192}).
$$
Indeed the slice commutes with common spatial translation by invariance of the individual states. The squared norm of the difference with the initial multiplier $m_d(H)^{1/2}$ is twice the original weighted square by (AM). Since $m_d$ is bounded and comparable to $1-e^{-dE}$ this bounds $\delta_d(A_i)$ by $C(\gamma+L^{-1/4096})$. The one-group theorem gives the same bound on $J(A_i)$.

### An interaction averaged over one variable

Fix an interaction $B$ centred in each of its $k\ge2$ active groups. Give each active group an independent displacement on a short interval of length comparable to $g$ on its own axis. Write $B(u)$ for this tensor in the actual representation. Use real polynomial reproducing kernels of degree $n\asymp L^\tau$, $\tau=2^{-16}$, on these intervals with first norm $O(1)$ and supremum $O(n/g)$ as in [the two-displacement calculation](YM4_Polar_Interaction.md#the-two-displacements-together). At fixed placements of all but one active group let $\bar B$ be the one-variable average. Uniformly in those placements,
$$
                 \delta_d(\bar B)
                       \le L^{-1/4096+\tau+2\beta+o(1)}.         \tag{18}
$$

Indeed write the integral as the mean over an offset of regular grid sums with $N_1=\lfloor L^{1/4096}\rfloor$ points in the interval, comprising one point per subinterval of equal length, at the same fractional offset. The weights have maximum at most $C n/N_1$. They have bounded absolute sum for the usual smooth reproducing kernels. Alternatively to avoid a derivative requirement, use the product of the absolute sum and the maximum for the diagonal square sum, and bound the off-diagonal absolute sum by $C n^2$. The mean of the absolute sum is bounded by the kernel first norm, which is enough for the diagonal estimate below.

Apply Jensen in the offset and (16). For a fixed $|t|\le\sqrt d$ apply (15) to $W=B-\alpha_t B$. Its slice at the displaced group is zero by the individual centring. The enlarged real time support uses thickness $O(\sqrt d)$ and all the grid spacings satisfy (6). By (17) the integral of $M^2$ against (16) is at most $L^{2\beta+o(1)}$. The diagonal squared norms have the same integral bound by the actual displaced estimate after (17). Thus the diagonal contribution after averaging the offset is bounded by $C(n/N_1)L^{2\beta+o(1)}$. For the distinct pairs (15) costs at most $n^2 L^{-1/1024+2\beta+o(1)}$ after integration. The two powers imply (18), since the omitted Cauchy tail is negligible. No spectral clipping of one position in a noncommuting matrix has been used.

### Restoring the original placement

Apply the real energy multiplier $m_d(H)^{1/2}$ to $B(u)\Omega$. The real Gram pairing at $u,v$ vanishes unless at least one $|u_i-v_i|\le C d$, by commutation of the whole generated algebras over the two small time margins. Use inclusion-exclusion on these conditions in the squared norm of the average in all variables. For each term with just one condition choose a different variable. Average both its copies before taking absolute values, using (18) and Cauchy–Schwarz. For two or more conditions use the displaced actual drop bound in (17). Each constraint costs $C d n/g$ by the kernel bounds. Thus for the full average $\widetilde B$,
$$
    d^{-1}\|m_d(H)^{1/2}\widetilde B\Omega\|^2
       \le L^{-1/4096+2\tau+2\beta+o(1)}
                                  +d L^{2\tau+2\beta+o(1)}
       \le C L^{-1/8192}.                                       \tag{19}
$$
Take the degree $n=\lceil C' L^\tau\rceil$ with $C'$ large enough for the following reproduction. On $H\le C'' L^\tau$ the error in replacing $\widetilde B$ by $B$ in (19), in the unsquared norm divided by $\sqrt d$, is at most
$$
             C\sqrt{C'' L^\tau}\,e^{C'' L^\tau+C g^{-5}}
                                                 2^{-n} K_0 .
$$
Use the separate analytic column estimates with heat one and shorten the reproducing intervals by a fixed factor in units of $g$ so their lengths are within half the radii of the discs. The first norms of the other kernels are bounded. This proves a bound $C L^{-1/8192}$ on the energy integral through $C'' L^\tau$ for each interaction at its original placement. The individual marginals already have bounded $J$. For $\ell\ge L^{-\tau}$ the part of the original $C_\ell$ above this cutoff costs $C e^{-c C''}J$ by the dyadic bands in (B). On the retained interval use the finitely many component bounds and $(e^{-\ell E}(1-e^{-\ell E}))^2\le C E$ for $\ell\le1$.

For $\ell<L^{-\tau}$ move the **whole original** operation by a single displacement parameter along the individual axes. The scalar $\delta_d(A(u))$ on a real interval of length comparable to $g$ is at most $L^{2\beta+o(1)}$ by (17). Discard the $|t|>\sqrt d$ tail of (16) for the curvature estimate. For every retained $t$ the integrand is the scalar vacuum expectation of the displaced single-row operator $(A-\alpha_t A)^2$ in enlarged groups. Its analytic bound on the common disc is $K_0^2\exp(Cg^{-5})$ times a constant, uniformly in $t$. The integral has the same bound by weak integration. At each point of a smaller real interval use the Taylor polynomial of degree $C(1+\log L)$ on an interval with a spare factor two in the disc. Its supremum on that real interval is at most $L^{2\beta+o(1)}$ and the second derivative at its centre is exact. The polynomial derivative bound gives curvature at most $g^{-2}(1+\log L)^4 L^{2\beta+o(1)}=L^{2\beta+o(1)}$.

For clarity, at $\lambda\ge1/\ell$ use an even reproducer of degree $\lceil C g\lambda\rceil$ on the common interval with first norm bounded, supremum $C\lambda$, and absolute second moment at most $C\lambda^{-2}$, as in [the initial-change proof](YM4_Polar_Histories.md#a-finite-drop-bound-at-every-length). In the weighted norm of the averaged column the real Gram pairing vanishes outside $|u-v|\le C d$. The bound by Cauchy–Schwarz and the absolute convolution density therefore costs
$$
             C d\lambda\left(\delta+\lambda^{-2}L^{2\beta+o(1)}
                                             +C\sqrt d K_0^2\right)
$$
in squared norm. The linear term of the Taylor estimate for the initial drop integrates to zero by evenness of the absolute kernel. Reproduction through $\lambda$ uses heat a fixed multiple of $g$ and has squared error at most $C d\lambda e^{-c g\lambda+C g^{-5}} K_0^2$ by choosing the degree constant sufficiently large. These bounds are uniform since $g\lambda\gg\log L$ and $\tau>\beta$. Summing the low-band estimate with the heat at $\ell$ yields $C_\ell\le C$. Explicitly on $E\le1/d$ the multiplier of $C_\ell$ is at most $C(\ell/d)e^{-\ell E}m_d(E)$, and the high tail costs $C\gamma$. Use cutoffs $2^j/\ell$ and sum the resulting geometric-exponential series.

Choose $C''$ large in the earlier tail, absorb in the maximum defining $J$, and restore the scale by $(\delta+K^2 L^{-2-2\beta})^{1/2}$. Use $\delta\le C\sqrt{J\gamma}$ from (B) to obtain (1). Bounded strong approximation in the faithful spatial product passes (1) from finite tensors to the join. All auxiliary grids, numbers of terms and heat lengths are fixed in the selected representation before the estimates in $d$. Restoring $R$ gives the stated range.

## Arbitrary amplitudes at fixed positive times with one unrestricted group

For the full collection of sharp row groups with a single additional unrestricted group, (1) has a consequence requiring no bound at all on the amplitudes or moments. Let $J\le1$, $\gamma\to0$ and $d\downarrow0$. Then for every $\epsilon>0$,
$$
                  \|(1+H)^{-\epsilon}(A-\omega(A))\Omega\|
                                      \longrightarrow0 .         \tag{20}
$$
This includes every fixed positive heat time. Here the sharp groups must belong to the common spatial multiplication algebra, also under the spatial translations used below. No condition of this sort is made on the last group.

Centre $A$ and take its clip $F$ at height $L^{1+\beta/2}$. Call the last axis $e$ and choose $x=C d e$ with $C$ large enough for (AM). For each other group of axis $e_i$ choose $y_i=C_i d e_i$ with its corresponding constant. Increase $C$ further so displacement by $x+y_i$ still separates the last group from itself for each $i$. This follows from the axial lower bound on the distances, losing at most $|y_i|$. For $z=x$ or $x+y_i$, the translates of the sharp observables commute with the original sharp ones, the last two copies commute by separation and all different groups retain their clearances. Thus $A$ commutes with its translate and
$$
        \|(F-\tau_z F)\Omega\|\le\|(A-\tau_z A)\Omega\|
                                  \le C'\sqrt\gamma\to0 .
$$
Use (10) without grids on the square of the clipped difference to see that its product norm is at most $L^{\beta+o(1)}$, since its operator bound is $O(L^{1+\beta/2})$. This checks (13) for each group and each indicated shift. Consequently every product marginal of the clip has vanishing spatial differences there. Subtracting the shifts gives the same result at $y_i$ for the $i$th marginal. The argument of (AM) bounds each marginal drop by the corresponding squared difference up to a fixed constant. It follows that the centred marginal columns vanish in all the indicated negative norms by (B) and the uniform band bound. Use [the joint term estimate (6)](../10-Time-faces/YM4_Selected_Intervals.md#removing-all-joint-terms-at-fixed-positive-time) with $\zeta=\beta/2$ to restore the original column. This proves (20). Without the last group all sufficiently small spatial shifts commute and one uses just the individual axial shifts. The estimate does not bound bands with lengths tending to zero.

## Proof on compact representatives without any closure under real time evolution

We give the change needed to derive (1)–(2) using just the original compact microscopic matrices, independently of the finite-section strip result. Assume the groups have reducing representatives in one fixed compact enclosure on the near face. Use compatible spatial displacements first, enlarging the enclosure. Strong continuity on each fixed finite tensor removes this restriction. In this proof one does **not** assume a compact representative for the join of one such group and its real time translates.

For single-time estimates one uses [the uniform heat approximation (2)–(4)](YM4_Polar_Operations.md#a-uniform-estimate-on-two-successive-compact-operations) on the joins of compact spatial placements. In particular (3)–(15) above apply to those single-time groups. Real translations occurring in proving estimates on a coordinate, including the adjoint estimate in (11), only use ordinary polar commutation and the spectrum condition at the enlarged support. The nuclear approximations are made before those replacements. Estimate (13) on the original spatial differences needs no other assumption. For (17) and the initial drops of the displaced operations use [the comparison (2)](YM4_Quantum_Histories.md#the-product-state-comparison) on $A^2T_d-A T_d A$. The product column norm is at most $\|A\|\sqrt{\delta_*}$. This gives exactly (17) and its displaced version. For curvature at short lengths use [the holomorphic bound (8)](YM4_Polar_Operations.md#displacements-of-joint-kernels) with the two original compact slots. Its bound for the scalar is at most $C K_0^2\exp(Cg^{-5})$ at the decreasing gaps by the proof of [the uniform margin (9)](YM4_Quantum_Histories.md#vanishing-angular-gaps-and-arbitrarily-many-patches). The real estimate and the polynomial argument are unchanged. This leaves only (18).

### Keeping the two times on the other groups

Write the interaction as $B=\sum_a X_a Y_a$ in the last notation of (15), with $X_a$ in the join $\mathcal X$ of the other active groups and $Y_a$ in the centred part of $\mathcal Y$. The tensor can be taken with Hermitian entries by real expansion and symmetrisation. Subtracting the $\mathcal Y$ means does not change it. Write $Y_{i,a}$ for the placements on the first grid in (18). For distinct positions we have, with every fixed inverse-power accuracy,
$$
 \langle B_i\Omega,(1-T_d)B_j\Omega\rangle
   =\sum_{a,b}\omega\big(Y_{i,a}Y_{j,b}
                   (X_a X_b T_d-X_a T_d X_b)\big)+O_M(L^{-M}).
                                                               \tag{21}
$$

To verify (21) use the Cauchy integral of $\omega(B_i\alpha_t B_j)$. For $|t|\le\sqrt d$ freeze the time of just $Y_{j,b}$ at zero, retaining $\alpha_t X_b$. In the scalar with this last $Y$ at variable time $q$, there is a real interval of commutation with the other entries of radius at least $c g L^{-1/4096}$. The upper and lower analytic bounds are $C K_0^2\exp(C|\operatorname{Im}q|^{-5})$. Indeed move the last $Y$ through the other entries on the real diameter and use the nuclear expansion of its heated vacuum column or its adjoint in the respective orders. Each scalar slice of the $j$ tensor has norm at most its dual norm times $K_0$, preserved under $\alpha_t$ on $\mathcal X$. The $i$ tensor stays intact. For real $q$ on a smaller interval the bound is $K_0^2$ by the faithful product with the separated translates. Thus the polynomial argument of (5) bounds the derivative by $C K_0^2$ times a fixed power of $L$, uniformly at every such $t$. The frozen error is negligible. For the frozen real expression use
$$
               \sum_{a,b}\omega(Y_{i,a}Y_{j,b} X_a U(t) X_b)
$$
since the groups commute over this time range. Since $B_i$ commutes with $Y_{j,b}$ the scalar has $B_i$ on the left. Only small real times have this product norm bound, since $Y_{j,b}$ need not commute with $\alpha_t X_b$ at large $|t|$.

More precisely, the estimate needed here is local. On $|\operatorname{Re}z|\le c g$, $0<\operatorname{Im}z<c g$ put
$$
                    F(z)=\sum_b\omega(B_i Y_{j,b} U(z) X_b) .
$$
For $\operatorname{Im}z=v>0$ one has bound $C K_0^2\exp(C v^{-5})$ by the nuclear column of $X_b$. At real $z$ in that interval the bound is $K_0^2$ by the product norm. A uniform bound on a smaller upper neighbourhood of zero follows by separating $Y_{j,b}$ from $X_b$ at their positive gap, **with $B_i$ retained on the left**. On the upper side one needs the vector $\sum_b Y_{j,b} U(z) X_b\Omega$. At real $z$ its norm is at most $K_0$ in the commutation interval. Use a narrow upper half-rhombus of real radius $c g$ with suppressor $\exp(-C g^{-5}(1-w^2)^{-6})$ after rescaling. On the upper edges it absorbs $C v^{-5}$, and on the real diameter its modulus is at most one. At fixed finite tensor length the vector is bounded through the tips. The maximum principle gives a bound $K_0\exp(C g^{-5})$ on the smaller upper half-disc. The Poisson representation in this half-disc at $i d$ differs from the real Cauchy integral restricted to $|t|\le\sqrt d$ by $O(K_0^2(\sqrt d+(d/g)e^{C g^{-5}}))$. Indeed the semicircle has harmonic measure $O(d/g)$ by the elementary half-disc formula. For the diameter data compare to the whole upper half-plane solution with these data extended by zero, whose difference on the arc costs at most $K_0^2$. The discarded portion of the real integral has Cauchy mass $O(\sqrt d)$. This proves (21) at the requisite accuracy.

### The column estimate on a two-insertion word

On $\mathcal X$ take the two-length input with sum Haagerup norm as in [the interval-word estimate](YM4_Polar_Orders.md#the-corresponding-bound-for-an-interval-word), lengths $0,d$ and total length $d$. Denote its operator by $W(z)$, with $U(tz)$ for the internal propagation and $U((d-t)z)$ on the right. The adjoint column at $i$ has the following version of (11) on the **forward** product column:
$$
   |\langle T_s(W(i)^*-\overline{\omega(W(i))})\Omega,u\rangle|
       \le L^{-1/2+o(1)}\|W_*(i)\Omega_*\|
                + L^{-3/2+o(1)}\|\text{input}\|_h,\quad \|u\|\le1 .
                                                               \tag{22}
$$
The same holds in the other order. We supply the changes to (11).

Use the independent internal lengths and common total length of [the specified-order construction](YM4_Quantum_Histories.md#approximating-in-a-specified-order), padding on the left for the reversed adjoints. In a simple term with $k$ active groups start consecutive groups at distances $t+dz$ in that order. For real $z,t$ in the available range, reversing the group order uses $-t-2dz$ between completed words and moves the first time by $(k-1)(t+dz)$. At the point $t=-dz$ all starts agree. On the actual matched tensors that value gives the indicated simultaneous word, in the reversed case the reverse adjoint with the common left padding. In particular there is just one total padding on the simultaneous word. Inactive terms are multiples of the same total time translation. The additional translation in the reversed order is on the side of the fixed heated vector, and the motion disc is chosen small so that half of $s$ remains. The continuation and the two rhombi in the scalar construction then apply with this spare heat on the left. To make explicit the bound, on the edges with positive gaps use the two-insertion nuclear approximation on each compact group with a fixed portion of the adjacent heats. For the first deformation at complex internal times distribute fixed fractions of the internal heat to the individual entries, as in the proof of (8) of the polar operation estimate. At the first entry use also the remaining outside heat. The bound on the narrow strip is $\exp(Cd^{-6})$ times the tensor cost, absorbed by the second suppressor as before. Thus on the common smaller disc we have cost $\exp(Cg^{-5})$ on simple unit inputs and the same times the sum of the products of the two joint norms for matched inputs. This works for the full Haagerup norm on the **joint** group as well. At a retained heat the scalar coefficient obtained by slicing all groups is a product of local Haagerup functionals and has joint Haagerup norm at most the product of their norms. In fact tensor the two state representations and the middle contractions in [the slicing identity (7)](YM4_Polar_Operations.md#slicing-two-tensor-products-at-once). Apply the row and column bound to the **sum over a joint row index before taking its norm**. The same applies in the first deformation, where the two individual scalar functionals give such a two-slot functional. All norms here are taken separately at the two matching lengths.

Proceed with the positive heat extrapolation and suffix projections used for (11). The last slot obeys (6) of the two-order calculation. At a middle slot first use the Cauchy replacement in [the intermediate-group proof](YM4_Quantum_Histories.md#at-an-intermediate-group). In the forward order the local operation uses $X\alpha_t Y$ integrated over $|t|\le\sqrt d$ at Cauchy scale $d$, and at length zero use $XY$ itself. On the vacuum the error is $O(\sqrt d)$ on the Haagerup ball. Between two spare heats the operator error is $O(\sqrt d/g)$, valid for the adjoint as well by taking adjoints of the whole difference. Thus one can use the adjoint of this **same** replacement on a reversed middle slot. Average it along the axis at width $d^{1/4}$ to apply the two-order column comparison in the proof of (11) with thickness $O(\sqrt d)$. Its vacuum norm is bounded by the original forward column norm plus $O(d^{1/8})$ on the input ball. The incoming-vector occupation bound applies to its square, also for the enlarged thickness. The same Cauchy replacement, or the version with left padding added to the adjacent heat, gives the required polynomial-cost preparations of the suffixes. Hence the middle functional still has cost $L^{o(1)}$ against the forward column and $L^{-1/2+o(1)}$ on the error. The projection argument with threshold $\sqrt L$ and one vacuum end gives (22). The subtraction of the actual mean uses (2) of the several-group comparison. Its norm cost on the joint row-column presentation follows by the same joint slicing observation above. This proves the estimate first on finite tensors and gives the graph decomposition by Hahn–Banach there, so a linear selection of extensions on the completed word space is unnecessary.

### Evaluating (21)

Take the pair of algebras consisting of the whole $\mathcal X$ group and the two $\mathcal Y$ placements. In the $\mathcal X$ slot take
$$
     W_{ab}(z)= X_a X_b U(dz)-X_a U(dz) X_b.
$$
In the other slot take $Y_{i,a}Y_{j,b}$ at zero duration. The order with $\mathcal X$ first uses external parameter $t$, and the order with $\mathcal Y$ first uses $-t-dz$, by real reordering. At $z=i,t=-id$ the latter is exactly the right side of (21) before its error. For the continuation one can equivalently pad the second slot on the right to length $d$ and use the same two-word proof, since the added padding acts on the vacuum in the first order and cancels a matching negative external length in the second. The tensor cost is $O(K_0^2)$ by (7) of the polar operation estimate. Apply the extrapolation and orthonormal expansion of (15), now with the compact two-insertion approximation on $\mathcal X$. Direction vectors formed from actual word images have the required preparation property for (9), since the preceding Cauchy replacement after the spare heat costs $O(L^C\sqrt d/g)$ in norm.

For the product of the true $\mathcal X$ and $\mathcal Y$ vacua, the pairing is between $B_i\Omega$ on this product and
$$
            \big((1-T_d^{\mathcal X})\otimes1\big)
                              B_j(\Omega_{\mathcal X}\otimes\Omega).
$$
The first norm here can be $O(L^{1/2+\beta+o(1)})$. To use the first term of (15) one therefore needs a further gain. Use the **common** $X$ column on both ends, distributing the positive square root of $1-T_d^{\mathcal X}$ equally. This is valid by expanding the scalar with the two $\mathcal Y$ entries in their indicated order. The operator tensors after this left multiplication on the $\mathcal X$ factor have norms at most $K_0$ and their $\mathcal Y$ slices vanish. Both squared column norms are at most $L^{2\beta+o(1)}$. Indeed in the all-product state the partial drop is bounded by the total one from (17). To replace the state on $\mathcal X$ only, apply the two-length scalar comparison to the sum with coefficients $\omega(Y_aY_b)$ using the **same placement on the two sides** for this norm calculation. Its joint two-slot cost is at most $2K_0^2$ by the vacuum row and column. Its product column has norm at most $K_0\sqrt{\delta_*(B)}$, by the partial heat multiplier and the final vacuum slice. Thus the bound follows from (17). Use (4) on the adjoint of the first left-multiplied tensor and the second tensor. The interpolation uses only the $\mathcal Y$ placements and (3) applies to the second tensor. This gives cost $L^{-1/2+2\beta+o(1)}$ for the product contribution.

For the difference from that product, use (22) on each coordinate of the $\mathcal X$ word. Its Hilbert term again gives the scalar in the proof of (15), now with the additional contraction $(1-T_d^{\mathcal X,*})\otimes1$ between the two operators. Here $\mathcal X,*$ denotes the independent product on the other groups. Incorporate the contraction into the second tensor on the left. Its column has norm at most $\sqrt{\delta_*(B)}$. Each error functional in (22) at length $0$ or $d$ is bounded for the Haagerup norm. The two state factorisation (7) cited above gives two auxiliary representations with a contraction between them. Absorb it into the second operator. One may put both representations on their direct sum with the indicated off-diagonal block for this operator. Thus (3), (4) and (9) apply with precisely the norm costs of (15). In particular the error term costs $L^{-3/2+o(1)}L^{-1/2+o(1)}L^{-1/1024}K_0^2$. This bounds every distinct-position pairing (21) by $L^{-1/1024+2\beta+o(1)}$. The diagonal uses (17) in the original representation. Averaging the grid sums of these drop pairings proves (18), with no use of the joint algebra at two different real times. All later steps of (19) and (1) follow as before.

## Clearances that are powers of the single logarithm

There is another bound when the clearance is much smaller than (9) of the several-group estimate. Work in units $R=1$. Let $0<g\le1$ be a small fixed fraction of the mutual clearances of the fixed number of groups, allowing the placements below. In the original polar regions, with the same heat inputs, one has
$$
         J\le C\left(\gamma+
                  \frac{g^{-6}+g^{-1}\log(e L)}{L}K^2\right).
                                                               \tag{23}
$$
In particular $g\ge c L^{-\alpha}$ for $0<\alpha<1/6$ gives the power $L^{-1+6\alpha}$ on the squared operator bound. The gap is now a power of $1+\log(R/d)$ itself. In particular (AL) holds uniformly in this geometry for $\|A-c1\|^2\le C_0 L^{1-6\alpha-\epsilon} J$ for some scalar $c$ and fixed $\epsilon>0$.

Here is the proof. Subtract an optimal scalar. If $g^{-6}\ge L$ the result is immediate. Otherwise translate the groups together by the same real parameter $u$ along their respective axes within a sufficiently small fixed fraction of $g$. Use the resulting $A(u)$. For $t\ge d$ let $v_t(u)=(tH)^{1/2}\widehat f(tH) A(u)\Omega$ with the time density of (AM). Its real Gram pairing vanishes for $C t<|u-v|$ on this interval, taking $t\le c g$, by the separate polar separations and mutual clearances. For a real reproducer $k_n$ of degree $n$ there, write $b_n=\int k_n(u)A(u)\Omega\,du$. The bound on the difference interval gives
$$
   \|H^{1/2}\widehat f(tH)b_n\|^2
                        \le C\int |k_n(u)|^2\|v_t(u)\|^2\,du .
$$
Sum over dyadic $t$ from $d$ to $c\min(g,\lambda^{-1})$, for $1\le\lambda\le d^{-1/4}$. There are at least $c' L$ such terms for large $L$, the left multiplier after removing $H^{1/2}$ is bounded below on the retained band, and $\sum_t t E|\widehat f(tE)|^2$ is bounded uniformly. The squared kernel integral is $O(n/g)$. This proves
$$
           \|Q_\lambda H^{1/2} b_n\|^2\le C n K^2/(g L).
$$
The heated displacement disc at heat $c'g$ costs $\exp(C g^{-5})K$ in norm. After restricting the real interval within half the disc, the error in reproducing $Q_\lambda H^{1/2} A(0)\Omega$ is at most $C\sqrt\lambda\,\exp(C g^{-5}+c'g\lambda)2^{-n} K$. Take $n$ the ceiling of $C'(g^{-5}+g\lambda+\log(eL))$. We obtain
$$
   \int_{0<E\le\lambda} E\,d\mu_a
        \le C\big(\lambda+g^{-6}+g^{-1}\log(eL)\big)K^2/L .
                                                               \tag{24}
$$
For $\ell\ge d^{1/8}$, summing the cutoffs at $2^j/\ell$ bounds $C_\ell$ by the second term in (23). The tail past a fixed multiple of $d^{-1/4}$ costs at most $C e^{-c d^{-1/8}}K^2$.

For $\ell<d^{1/8}$ use the single common displacement proof after (19). The scalar initial drop has holomorphic bound $K^2\exp(C g^{-5})$ and real bound $C K^2$. In the compact two-time proof this follows from the two deformations in (8) of the polar operation estimate. At the tips of the second rhombus the narrower estimate $\exp(Cd^{-6})$ is absorbed by the suppressor with exponent $-c g^{-5}\rho^{-8}$ for $\rho\le C d/g$ since $g^{-5}\le L$. Use a polynomial of degree $C'(1+g^{-5})$ on the smaller interval to bound the real second derivative by $C g^{-22}K^2$. The even reproducer at degree $\lceil C g\lambda\rceil$ gives through $\lambda\ge1/\ell$ the weighted bound
$$
              C d\lambda\big(\delta+
               (g^{-22}\lambda^{-2}+e^{-c g\lambda+Cg^{-5}})K^2\big).
$$
The additional costs are $O(K^2/L)$ inside the parentheses. Sum as after (19) and absorb $\delta\le C\sqrt{J\gamma}$. This proves (23). The argument uses no rank truncation at the decreasing gap after establishing the displacement discs. Here and in (24), real placements of a finite tensor suffice before bounded strong approximation.
