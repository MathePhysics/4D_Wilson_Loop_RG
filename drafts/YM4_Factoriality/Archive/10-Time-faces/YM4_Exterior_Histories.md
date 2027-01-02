# Full exterior histories between the two rows

Use the [same selected probability and single-cut hypotheses](YM4_Endpoint_Cancellation.md). Let $A=A^*\in M_{R+d}$, $a=A1$, and write $a_t$ for its periodic row representative. Use compact boxes $K_1,\ldots,K_m$ in space with the following geometry. For each $i$ there is a translated coordinate plane with $K_i$ strictly on its positive side and both the larger ball and **all the other boxes** strictly on its negative side. Either sign of each coordinate is allowed. For example one can take the two opposite ends in each of three directions with the cross coordinates kept inside the faces.

Let $D$ be a joint reading, bounded by $K$, on **all** the links in these boxes between times $0$ and $h$, including the ends. It may vary at every cutoff. For sufficiently small positive compatible $h$,
$$
   \left|\mathbb E_\nu[(\overline{a_0}-a_h)D]\right|
           \le C h\,\|A\|^{1/2}\|a\|^{1/2}
                                  K^{1/2}\|D\|_2^{1/2}.           \tag{1}
$$
The constant depends on the fixed geometry. For one box of distance $r$ from its plane there is the stronger bound $C(h/r)\|A\|\|D\|_2$. No real time smearing is required in this statement. For a real column of finite half-energy the sum of the squared predictions of its successive increments, using these histories over each respective increment interval, tends to zero. For a purely imaginary column the endpoint combination in (1) is a sum.

## A common operator on the full space of compact readings

Use $\mathcal H_c$, $H_c$ and the compressions $A_i$ of left lifts from [the two-row proof](YM4_Endpoint_Cancellation.md#agreement-of-the-extensions). In fact they agree on all of $\mathcal H_c$. Here and below each plane is placed with fixed positive margins.

For two nonopposite directions take a bounded, positive-clearance, upper reading $F$ far on both negative sides, and a compact spacetime packet $P$ far on both positive sides. For each cut separately, the [two-cut identity](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352) gives one scalar function of the Euclidean time displacement $u$ of $P$. It has values
$$
      \langle F,A_i[\tau_u P]\rangle\quad\text{when the packet is upper},
 \qquad
      \langle[\Theta\tau_u P\cdot F], A_i1\rangle
                                      \quad\text{when it is lower}.
$$
Indeed the other external reading is the vacuum. The identity uses the time face only to evaluate the two orders. On the spatial reflection space the packet has a strictly positive margin throughout the time translation. The [tangential spectrum estimate](../07-Grids-and-energy/YM4_Euclidean_Planes.md#transmission-between-two-parallel-observation-regions) therefore continues the function through a strip about the **whole real line**. The two functions agree when the packet is lower since $A_i1=A_j1=a$. They agree also when it is upper by uniqueness. The allowed upper vectors in each argument are total, by independent spatial translation into the two open intersections and spatial analyticity of positive-clearance columns. This proves $A_i=A_j$ on $\mathcal H_c$. An intermediate perpendicular direction handles opposite ones. Write $\widetilde A$ for this common operator.

For one packet occupying $[0,h]$ use the same identity with both external readings empty. At $u=0,-h$ it gives precisely the two terms in (1), by conditioning on the time faces, reflection and translation. One can first put each packet strictly on its side in time and then use continuity of the row column at the endpoint. On the spatial reflection space the packet vector has the form $e^{-(r/2)H_x}[P']$ with $\|[P']\|\le\|P\|_2$. Its tangential derivative costs at most $C\|P\|_2/r$ by the tangential spectrum bound. The norm of the two-cut functional is at most $\|A\|$ by the empty-external-reading calculation. This proves the one-box assertion for a completely arbitrary packet.

## Several boxes

First use finite partitions on the packets with a bounded joint table. For a single product of readings, displace the packets individually by $u_i$. When all the packets avoid time zero, evaluate with $\widetilde A$ between the reflected lower product and the upper product. Fix all displacements except $u_i$. The other packets are strictly on the negative spatial side of the $i$th cut. The two-cut identity therefore gives a single analytic function of $u_i$ through the interval where the packet meets time zero. The operator on the two sides is the common $\widetilde A$ just proved. This applies to every mixed ordering, and hence to finite sums by linearity.

There is a bound independent of the partition sizes when the other displacements are all positive. For each label $k$ of the $i$th packet keep its indicator on the positive spatial side, and take the full corresponding row of the joint table on the negative side. This latter upper reading has supremum bound $K$. Its two-cut functional has norm at most $K\|A\|$ by the squared-kernel estimate with one external reading empty. Reserve half the spatial margin to allow complex $u_i$, reducing the indicator vector to a packet at a smaller fixed positive distance. The [sum of the reflected norms (8)](YM4_Separated_Rows.md#partitions-of-entire-spacetime-packets) is bounded there independently of the labels. Thus for the other $u_j$ real positive one has a uniform bound $C K\|A\|$ on a fixed complex neighbourhood of a positive interval $[0,b]$ in $u_i$. The number of microscopic links and times in the packet does not enter.

For detail on the joint continuation, rescale the small interval $[0,b]$ to $[-1,1]$ and use its interior first. The separate bounds yield continuity to the closed real cube by the one-variable derivative bounds. Integrating a Chebyshev coefficient first in a variable of maximal degree gives a bound $C_m K\|A\|\exp(-c\max_i k_i)$ for the coefficient of multi-index $(k_i)$. This is summable on a product of smaller ellipses containing a neighbourhood of zero. Consequently the entire table has a continuation there bounded by $C' K\|A\|$. It has the prescribed values when some or all of the $u_i$ are slightly less than $-h$. Indeed continue one variable at a time. With all the other packets strictly on their indicated sides, uniqueness in that variable identifies the result with the two-cut expression. For mixed orderings only uniqueness for the fixed finite sum is needed. The norm bound comes entirely from the original positive cube.

## Removing the bound on the number of labels

It suffices to preserve the two endpoint values and the values at common positive displacements on a countable dense interval. Approximate the physical vector $a$ in reflection norm by bounded compact positive-clearance readings, placed far from **all** the boxes in each spatial coordinate. Such placements are total by spatial analyticity using an open corner of translations. In the upper ordering the pairings with an approximant are ordinary selected expectations with its reflected lower reading. Use the opposite reflection for the lower ordering. The cost of the approximation is at most its norm error times the common supremum bound on $D$.

For any finite collection of these pairings approximate the table by a bounded sum of separate products without increasing its supremum bound. Here is the justification for spacetime packets. Use the [weighted matrix argument across a spatial gap](YM4_Endpoint_Cancellation.md#a-spatial-gap-and-the-joint-reading) on the first packet against the remaining group. It applies literally to compact spacetime boxes. The free intervals are in a spatial direction and the eight copies in a group are separated in the three remaining directions, with the comparison cell chosen much larger than the whole support. The extra upper or lower reading has disjoint projection and is kept as a spectator. Choose the finite rectangular conditional average in the reference product, with references averaged over the finitely many pairings. This gives a finite sum $\sum_k 1_{E_k}D_k$ with $E_k$ disjoint labels of the first packet and $|D_k|\le K$ on the rest. Repeat for each $D_k$ using the next spatial gap. Already fixed indicators can be kept with the other readings on the opposite side of that gap. The label count is fixed at each preceding stage and the finitely many errors can be added. Throughout, the successive branches are disjoint on the preceding labels, so the final supremum bound is still $K$.

This proves simultaneous approximation of any finite set of the prescribed values in the ordered limits. Use increasing finite sets and decreasing errors. The common-shift analytic functions of the approximants are uniformly bounded by $C K\|A\|$ on a disc of fixed radius about zero by the previous calculation. Normal convergence on a smaller disc along a subsequence gives an analytic $F$ with
$$
            F(0)=\mathbb E_\nu[\overline{a_0}D],\qquad
            F(-h)=\mathbb E_\nu[a_hD],\qquad
          |F(u)|\le\|a\|\|D\|_2\quad(0\le u\le b')
$$
for fixed small $b'>0$. The final bound follows on the dense positive set from the **original** shifted reading and stationarity, then by continuity. At negative common displacements in $[-b',-h]$ the same bound follows by including the corresponding dense set as well.

Put $M=K\|A\|$, $m_0=\|a\|\|D\|_2\le M$. Cauchy's estimate gives $|F''|\le C M$ near zero, so a forward difference of length $b''\sqrt{m_0/M}$ gives $|F'(0)|\le C\sqrt{m_0 M}$. If $h\le b''\sqrt{m_0/M}$ integrate the derivative up to $-h$ using the second derivative estimate. Otherwise use $2m_0$ directly. Zero cases follow by uniqueness. This proves (1).

Finally clip each conditional prediction separately at height $K$. Over $b_0/h$ successive intervals the sum of their squared second norms is bounded by $2 b_0\|H^{1/2}a\|^2$. With $K$ fixed the sum of (1) against these predictions thus costs $O_K(h^{1/4})$ by Hölder. Remove the clips by the [uniform integrability after (27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). Only the finite-energy hypothesis on the observed column is used in this last passage.

## Including edges and corners

One may allow the following larger sets. Fix $b>R+d$ and $0<\epsilon<b-(R+d)$. Inside any fixed large spatial box take the six groups
$$
       \pm x_j>b+\epsilon,\qquad
       |x_i|<b-\epsilon\quad (i<j),\qquad j=1,2,3 .
$$
In particular the first pair can cover the entire ends including corners, with unrestricted second and third coordinates. The estimate (1) holds with constants depending on the box and the clearances. Here are details because a plane isolating the second or third group from the others may not exist at its given position.

We use an elementary continuation fact. Suppose $f(s,t)$ is bounded and holomorphic in $s$ on a fixed complex neighbourhood of a compact real interval for each $t$ in a real interval $I$, with common bound $M$. Suppose on an open subinterval in $s$ it has a uniformly bounded continuation in $t$ to a complex neighbourhood of $I$, with the same bound up to a constant. Then on the whole $s$ interval there is continuation to a possibly smaller neighbourhood of $I$, with bound $C M$. In fact the Chebyshev coefficients in $t$ are holomorphic in $s$ and bounded by $2M$ on its domain. They are exponentially small in degree on the subinterval. They remain exponentially small with a reduced exponent on the compact interval. Apply the two-constants inequality to the domain with a smaller closed segment of that subinterval removed. The harmonic measure of this segment is bounded below on compact subsets and tends to one on the interior of the segment. Equivalently use a still smaller segment for the desired real positions near the endpoints. Summation gives the assertion, with joint analyticity near the whole real interval. Several shift coordinates can be restored one at a time on a box. This proof also gives uniqueness of the continued values at a fixed nearby $t$ if they are independently known as analytic functions of $s$ and agree on the initial subinterval.

Apply this first to the finite partition tables. For the first pair of groups the two-cut proof gives analyticity with respect to **any** one of their tangential spatial displacements over arbitrary fixed real ranges. Indeed the corresponding tangential spectrum bound is the one used for time with the tangential axes permuted. The normal gaps are unchanged. When all times are positive the same uniform norm sum gives the bound $C K\|A\|$ throughout a fixed complex neighbourhood. For mixed signs with each packet entirely on its side, one has the same analyticity for the finite sum, without needing a uniform bound on its coefficients.

To treat the positive second group, translate the two first groups in the negative second coordinate until both lie strictly below the isolating plane of the second group. Use the opposite translations for the negative second group. These displacements preserve the first cuts. In an open range about these new positions the second group is isolated and has the independent time continuation of the preceding proof. Restore the original first-group positions by the continuation fact, using a small fixed positive interval $I$ abutting zero. It gives a fixed neighbourhood extending past zero. At negative times with the moved packet now wholly below the face, the assigned mixed ordering is analytic in the restoring displacements by the first cuts. Uniqueness therefore identifies it with the continuation. This last argument works for every initial choice of strict signs on the other packets. The same proof gives tangential analyticity of the second groups in the third coordinate over any fixed bounded range, by using that coordinate instead of time as the variable in $I$. No crossing in time is needed for this use.

Finally shift both earlier pairs in the third coordinate away from the third group to be moved. Restore their positions using the tangential assertions just proved. During these shifts none of the first or second coordinate clearances change. We now have the separate time continuations for all six groups with the required uniform bound on the positive cube and the required identifications for mixed signs. The joint Chebyshev argument applies as before.

For the passage of general tables across a spatial gap, divide off the first two groups in turn, then the second two and then the third. An indicator already fixed at a preceding stage need not have a disjoint projection on a **later** cutting axis. To avoid requiring this, at the later stage use the tangential displacements of the preceding groups just described. At the displaced positions the matrix argument applies, including the earlier indicators as bounded spectators. For precision one can perform the approximation on finite sets of displaced values of the pairing, taking successively denser finite sets in an open range where the cut is allowed. The analytic bounds for moving the earlier groups transfer convergence back by uniqueness and normal families. For an arbitrary table at the start of a later stage the earlier indicators are already fixed and separate. Their tangential analyticity against the as yet undivided table of the remaining groups follows from the preceding cuts, because that remaining table is a single bounded reading on the negative side of those cuts. For the second pair apply the same restoration of the first pair with the remaining table entirely on the allowed side. This works for either common time ordering. All these passages use only finitely many earlier indicators at a time. At the end the approximating tables retain the original supremum bound by the disjoint branching of the partitions. This proves (1) in the larger geometry without assuming independence at a touching face.

## Joint readings with interior measurements

Take $A=A^*\in M_{R+d}\cap M_{R-d}'$ and choose $g>0$ leaving strictly positive margins for all real translations $A(t)=\alpha_t A$, $|t|\le g$, at the exterior cuts. At times
$$
 0=s_1<\cdots<s_n=h,\qquad
 \sigma=\min_j(s_{j+1}-s_j)\ge h\exp(-g/(16h))
$$
use sharp compact row measurements on the inner side of all the cuts. Use the hypotheses of [the sharp multiplication result](../02-Reconstruction/YM4_Sharp_Multiplication.md#reduction-to-the-physical-sector). In particular their bounded functions are represented by multipliers reducing $\mathcal H_c$ and its physical subspace. Require each multiplier to commute on the physical subspace with $A(t)$ for $|t|\le g$. The inner order gives this for the admitted measurements with strict clearance inside $M_{R-d}$. Trivial labels are allowed. Use the same compact enclosures throughout.

Let $\mathcal D_h$ include these interior observations and **all the exterior links during the entire interval**, in one or several of the exterior groups above. Write $a=A_\chi1$ with real smooth $\chi$ supported in $(-g/4,g/4)$. For bounded joint readings $L$ in $\mathcal D_h$ we have
$$
 |\mathbb E_\nu[(\overline{a_0}-a_h)L]|
       \le C h\|A\|\|L\|_\infty .                              \tag{2}
$$
Here $C$ can depend on geometry, $g$ and $\chi$. For fixed $A,\chi$ the left hand side is $o(h)$ if $\|L\|_\infty\le1$ and $\|L\|_2\to0$. In particular, if $a$ is real,
$$
   \lim_{h\downarrow0}\frac1h
        \|\mathbb E_\nu[a_h-a_0\mid\mathcal D_h]\|_2^2=0 .       \tag{3}
$$
All finite lists of interior labels and times use the ordered limits first. The result concerns the limiting interior measurements, without access to their microscopic errors.

### Time covariance on the additional columns

Write $B(t)$ for the common compression of the lifts of $A(t)$ to $\mathcal H_c$. For any one cut a compressed left operation killing $1$ is zero. Indeed the lower ordering in the two-cut argument above vanishes, hence so does the upper ordering on the same two total sets. In particular $B(t)$ commutes with each indicated left multiplier. Their commutator is a compressed left operation since the multiplier reduces the space, and it kills $1$ by the physical commutation. One can first use the spectral partitions at continuity points, then take bounded strong limits.

We verify $B(t)=e^{itH_c}B(0)e^{-itH_c}$. Use the two-cut expression $G(t,w,u)$ with an upper left reading $F$ translated forward by $w>0$ and an initially upper right packet $P$ translated by $u$. Both start with positive clearance. When the latter is strictly lower the expression is
$$
  \langle [\Theta\tau_u P\cdot \tau_w F],e^{itH_c}A1\rangle .
$$
Increasing $w$ and decreasing $u$ by the same amount applies heat to the first vector. Thus $\partial_tG=-i(\partial_w-\partial_u)G$ there. This identity holds for all real $u$. In fact the holomorphic strip in $u$ from the spatial margin has locally uniform bounds in $t,w$ by the squared-kernel estimate. Continuity in $t,w$ follows first in the lower ordering and then on the strip by normal families. Integrate against smooth compactly supported test functions of $t,w$, move those derivatives to the functions and use analytic uniqueness in $u$. For $u>0$ this gives the weak Heisenberg equation between $e^{-wH_c}F$ and $e^{-uH_c}P$. These vectors span graph cores on each side since the unheated sets are total and arbitrarily small positive heats are available. Integrate the equation against time test functions, extend by graph approximation using the common operator bound, and conjugate by $e^{-itH_c}$ on the left and $e^{itH_c}$ on the right. The resulting weak derivative is zero, proving covariance. This avoids differentiating any microscopic lift.

### Displacing the exterior history

First take finite partitions of the interior labels $\mathbf i$ and of the exterior packets, with a table of bound $K$. Let $L_u$ shift all exterior packets forward by $u$, leaving the interior fixed. With $b(t)=A(t)1$, the functions
$$
 f_t(u)=\mathbb E_\nu[\overline{b(t)_0}L_u]\quad(u\ge0),\qquad
 j_t(u)=\mathbb E_\nu[b(t)_h L_u]\quad(u\le0)
$$
continue to a fixed disc around zero with bound $CK\|A\|$. Indeed for $f_t$ keep the entire interior history on the upper left side and for $j_t$ on the lower left side relative to time $h$. In the one-packet proof sum the spatially damped reflected norms on the right. Each corresponding left table is a single reading bounded by $K$. For several groups use the positive cube for $f_t$ and the negative cube for $j_t$ and the same continuation in tangential displacements as above. The fixed interior history stays on the permitted side of every spatial cut. At a time face the coincident interior measurement can be kept on its stated side by the multiplication identity, or approached using its ordinary second-norm continuity.

At $u=2h$ all the exterior packets are above even the last interior measurement. The two-cut identification for $j_t$ puts $B(t)$ just after that measurement. For $f_t$ it is just before the first. In both formulas the external vector after the last measurement is $e^{-hH_c}[D_k]$, where $D_k$ is the indicator of the joint exterior label at its original times and a positive shift is understood before restriction to the surviving space. This follows for each finite product by crossing the exterior packets one at a time. The heat gaps between the interior measurements are unchanged.

Insert $B(0)$ in those gaps with the holomorphic placement of [the intermediate-times argument](YM4_Endpoint_Cancellation.md#passing-the-heat-through-the-intermediate-readings). Time covariance and commutation on $\mathcal H_c$ glue the pieces into one function $F(z)$ for $|\operatorname{Re}z|<g$, $0<\operatorname{Im}z<h$, with edges $f_t(2h)$ and $j_t(2h)$. At any placement one partial heat interval has length at least $\sigma/2$. Sum the norms on that side with at least this much damping. When this is the upper side, **the suffix labels and the exterior label together** form one partition of a compact spacetime packet. On the lower side use the reflected prefix partition. In either case [the full packet bound (8)](YM4_Separated_Rows.md#partitions-of-entire-spacetime-packets) costs at most $\exp(C\sigma^{-6})$. Indeed in its proof take compatible widths and free gaps with common unit comparable to $\sigma$ and reserve at least a fixed fraction of $\sigma$ at the reflection. The whole packet fits in a fixed box. The four temporal groups use a fixed number of empty traces, including the traces at twice the occupied widths and at the half gaps. Their logarithms are bounded by $C\sigma^{-4}(1+|\log\sigma|)$ by the pressure argument preceding (3) there. Rounding out the occupied intervals leaves the free gaps positive. No cut within any group is used. On the other side, for each fixed label string on the damped side the remaining table is an ordinary reading bounded by $K$, so its vacuum column costs at most $K$.

Consequently $|F|\le K\|A\|\exp(C\sigma^{-6})$. With $M$ the supremum on the two horizontal edges, the same harmonic majorant as in the intermediate-times argument gives $|F|\le C_g(M+e^{-g/h}K\|A\|)$ on $|\operatorname{Re}z|\le g/4$. Integration against $\chi$ and integration by parts in the real coordinate bound the edge difference by $C_g h\|\chi'\|_1(M+e^{-g/h}K\|A\|)$. Moving from zero to $2h$ for the exterior displacements costs $O(hK\|A\|)$ by the fixed disc estimates. This proves (2).

### Small second norm

For $K\le1$ and $\|L\|_2\to0$ we have $M\to0$ by the two values at zero and the displacement estimates. For the movement error, the ordinary probabilities $\mathbb E|L_u|$ and $\mathbb E|L_u|^2$ have uniform second derivative bounds about zero. Apply the same spatial estimates to the two nonnegative tables with the identity insertion. Their continuations are the ordinary expectations for both signs by spatial transfer. Both values tend to zero at zero, so their first derivatives there tend to zero by nonnegativity. For each fixed small $u$ their upper limits are thus at most $Cu^2$.

The family $b(t)$ on the closed real interval is compact in second norm. Clip these row functions at height $B$ with uniform second-norm error $\eta(B)\to0$. For $u>0$ this gives
$$
 \limsup_{h\downarrow0}\sup_t |f_t(u)|
          \le C B u^2+C\eta(B)|u|,
$$
and the same holds for $j_t$ at $u<0$. Use the uniform second derivative bounds for $f_t,j_t$, divide the difference from zero by $|u|$, then send $u$ to zero and $B$ to infinity. The first derivatives at zero tend uniformly to zero. Thus each movement costs $o(h)$.

Finally approximate bounded readings on the limiting interior sigma fields by conditional averages on finite partitions together with the full exterior data. At each fixed $h$ these preserve both bounds on $L$. For an arbitrary joint exterior table and finite interior labels, approximate the two endpoint columns by bounded restart readings beyond the respective time faces, on the side away from the interval and with strict time clearance. This is the reflected prediction identity. Use [the finite product mixture (12)–(13)](../../Working/YM4_History_RG.md#separated-sets-of-arbitrary-shape) on the exterior groups with the interior labels and restart readings kept together as spectators. In the approximating mixture take common rectangular averages of each exterior table for each interior label, against the product marginals. This preserves both pairings to arbitrary accuracy and increases the actual squared norm by arbitrarily little, by conditional Jensen in the approximating measure with step densities. Keep the bound $K$. All these approximations may use errors smaller than $h^2$ at each fixed $h$. This proves both estimates on the stated fields.

For (3) clip the prediction itself at a fixed height. Its second norm is $O(\sqrt h)$ by the finite energy of $a$, so the small-norm assertion applies. The squared tails divided by $h$ go uniformly to zero with the height by stationarity, conditional Jensen and the [uniform integrability of the summed squared increments](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). Thus the unclipped pairing divided by $h$ tends to zero as well.

## Odd exterior readings and an unsmoothed input

Here take one separating coordinate plane with fixed positive margins and a compact enclosure on each side. Write $A=A^*$ for the physical left operator with lift as above, $a=A1$ real, and $D_h$ for **any** real reading of bound one in the left box during $[0,h]$. No time schedule is imposed on $D_h$. Write $J_h$ for an odd reading of the entire right box on the same interval. The two signs below are oriented as $a_0-a_h$.

### A bounded table with an arbitrary number of outcomes

On the left end row at time $h$ use a finite partition $f_i$ with multipliers reducing $\mathcal H_c$ and its physical space. It suffices for the calculation that they are genuine left multipliers and
$$
                  \widetilde A f_i1=f_i a .                      \tag{4}
$$
Here the same notation is used for a function and its multiplier. No commutation for an open interval of translates of $f_i$ is required. For each $i$ choose an odd right reading $J_i$ with $|J_i|\le1$. For $2h\le s\le s_0$ with fixed small $s_0$,
$$
 \frac1{\sqrt h}\left|\mathbb E_\nu\!\left[
          (a_0-a_h)\sum_i f_i(X_h)J_i\right]\right|
       \le C\left(s\|A\|+s^{-1/2}\|(1-T_h)a\|\right).           \tag{5}
$$
This is uniform in the partition, all right-hand tables and all interior labels satisfying the assumptions in the fixed geometry. One may replace $X_h$ by $X_0$ by simultaneous reversal. Use limits of finite partitions for a bounded joint table on the corresponding sigma fields.

In particular (5) applies to the original projection $p$ with a real column, without smoothing it, with the admitted inner sharp measurements. It also applies to any admitted crossing multipliers already shown to commute with $p$ at zero, under the additional hypotheses of their construction. The left inclusion supplies the exterior order and the commutant condition supplies (4) for inner measurements. The upper limit of the left side of (5) is zero by taking $h\downarrow0$ first and $s\downarrow0$ last. For $a\in\operatorname{Dom}H$ take $s=h^{2/3}$, giving $O(h^{7/6})$ for the unscaled pairing. The oddness requirement here is reversal of the right record alone.

### The displacement estimate after summing

We give the estimate also for a partition of the **whole** left history in place of $f_i(X_h)$. Denote its label by $I$ and write $L_u=\sum_i1_{\{I=i\}}\tau_u J_i$. Use the analytic functions
$$
       F(u)=\mathbb E_\nu[a_0 L_u]\quad(u\ge0),\qquad
       G(u)=\mathbb E_\nu[a_h L_u]\quad(u\le0)
$$
of the displacement argument above. Both are bounded by $C\|A\|$ on a fixed disc. We claim on a smaller fixed disc that
$$
                |F(u)|+|G(u)|+|F'(u)|+|G'(u)|
                              \le C\sqrt h\,\|A\|.               \tag{6}
$$
The statement includes $D_h J_h$ with both factors bounded by one, by simple approximation.

For all integers $m\ge1$ with $mh$ at most a sufficiently small fixed $b$, form the new table
$$
                   L^{(m)}_u=m^{-1/2}\sum_{k<m} L_{u+kh}.
$$
For each fixed left label the right-hand function has a uniform subgaussian tail in its **own** marginal. In fact for one odd $J$ let $r$ be its starting-row mean, and $J_k$ its successive copies. We have
$$
 2\sum_{k<m}J_k
   =\sum_{k<m}(J_k-r(X_{kh}))+
     \sum_{k<m}(J_k+r(X_{(k+1)h}))+r(X_0)-r(X_{mh}).
$$
The two sums are forward and backward martingale sums with differences bounded by two. The conditional exponential moment of a centred difference of this bound is at most $e^{2\lambda^2}$ by convexity and the cosine hyperbolic bound. Exponential Markov inequality gives the asserted tail. One may work in the stationary chain and then take the selected limits at the given $m,h$. Thus in the independent product of the two trajectory laws the same tail holds for the whole table, including arbitrary dependence on the label.

Under the true probability the tail decays faster than any fixed power of the height, uniformly in the tables and the small real displacements. Indeed on $|L^{(m)}_u|>K$ split the joint density relative to the product at $\exp(c K^2)$ for sufficiently small $c$. Use the preceding bound below the threshold and [the logarithmic moments (17)](../../Working/YM4_History_RG.md#entropy-of-separated-histories) above it. The entire records fit in fixed separated boxes.

Use a dyadic height decomposition of $L^{(m)}$. The piece between $K$ and $2K$ has analytic bound $C K\|A\|$ on a fixed disc by the two-cut argument with the whole right packet of duration $mh$. It is bounded by $C_p K^{-p}\|A\|$ on a fixed real segment inside the disc for every fixed $p$, by Cauchy–Schwarz and the tail just proved. Take a positive segment for $F$ and a negative segment far enough to the left of $-b$ for $G$, choosing $b$ small first. The harmonic measure of a shorter segment in the slit disc is bounded below on a smaller disc about zero. Thus the two-constants inequality, with $p$ large enough, makes the bounds summable there. Cauchy's estimate gives a derivative bound too. By uniqueness for the finite sum this proves
$$
  \left|\sum_{k<m} F(u+kh)\right|
      +\left|\partial_u\sum_{k<m} F(u+kh)\right|
                              \le C\sqrt m\,\|A\|
$$
on a common disc, and likewise for $G$. By decreasing $b$ retain a common disc for all the translated arguments. Taking the difference at $u+h$ and $u$ bounds $|F(u+mh)-F(u)|$ by $C h\sqrt m\|A\|$. Average this last bound for $m$ up to $\lfloor b/h\rfloor$, using the bound on the sum for the average itself. This proves the size estimate in (6). Shrink the disc once more for derivatives.

### Moving past the last row

For $u>h$ the continued difference in (5) is
$$
 F(u)-G(u)=
       \sum_i\langle f_i(T_h-1)a,\,e^{-(u-h)H_c}r_i\rangle,       \tag{7}
$$
where $r_i$ is the starting prediction of $J_i$ projected to the surviving space. In fact the first term has left column $f_i T_h a$, whereas the second has $\widetilde A f_i1$. This is where (4) and placement at the **later** endpoint are used.

Average (7) over $u=h+k h$ for $1\le k\le m$ with $mh$ comparable to $s$ and all positions inside the disc of (6). The vector paired with $(T_h-1)a$ is the prediction on the initial row of the averaged table with label $f_i$ on that row and the $m$ right readings after it, or its orthogonal projection. Indeed each right packet has a positive gap and multiplication by $f_i$ is genuine. Its norm is at most $C/\sqrt m$ by the true second moment of the normalised sum proved above. Moving the scalar from zero to this average costs $Cs\sqrt h\|A\|$ by (6). This proves (5). All label operations here are on the selected trajectory probability after the prescribed Wilson limits. In particular no growth of a bare divisor is compared with $\sqrt h$.

### A square-integrable right reading and arbitrary left histories

There is a related statement with $D_h$ arbitrary of bound one and **one** odd $J_h$ with just $\|J_h\|_2\le1$. For this product (6) still holds. Indeed for the summed reading the right second norm is at most one after normalisation by the negative correlations. The two-cut functional for the fixed bounded left reading has norm at most $\|A\|$. The positive spatial distance gives a disc bound times the ordinary right second norm. This proves the sum bound directly, first for bounded readings, then by odd clipping in second norm. Use the same differences of sums. This proof does not ask for any second moment of a product of two unbounded variables.

Suppose $\widetilde A$ is norm continuous under real time translation, as is the common extension of a smooth average with spare clearance. On a further extraction let the bounded left histories have weak-star limit $D$ in the trajectory probability. Let $g$ be its continuous row projection. Denote by $Y_h$ the interval operator of $D_h$, and by $r_h$ the starting prediction of $J_h$ on $\mathcal H_c$. There is a vector $w$ of norm at most $1/\sqrt2$ on a further extraction such that
$$
 \lim \frac1{\sqrt h}\mathbb E_\nu[(a_0-a_h)D_h J_h]
     =\lim_{s\downarrow0}
             \langle (M_g\widetilde A-\widetilde A M_g)1,\,
                                   H_c^{1/2}e^{-sH_c} w\rangle .   \tag{8}
$$
The right side has a finite limit, with error at a small fixed $s$ at most $Cs\|A\|$. In particular the left side vanishes if the two actions on $1$ agree for each limiting $g$. No spacing of the interior readings occurs in (8).

To verify it, the starting-row bound in the proof of (18) of [the additive calculation](../07-Grids-and-energy/YM4_Independent_Increments.md#a-martingale-up-to-an-error-of-zero-energy) gives $r_h=(1-e^{-hH_c})^{1/2}w_h$, $\|w_h\|\le1/\sqrt2$, by duality. This uses reversal of this one interval and needs no additivity of $J_h$. Take $w_h$ weakly convergent to $w$. For $s>h$ the two-cut difference at displacement $s$ is
$$
       \langle Y_h^*a-\widetilde A Y_h^*1, e^{-(s-h)H_c}r_h\rangle .
$$
For real $D_h$ the interval operators converge weakly to multiplication by $g$. In the row formula replace the ending vector by its time-zero value using ordinary second-norm continuity. Project the bounded weak limit to the continuous row sigma field. That multiplication preserves $\mathcal H_c$ because the weak limits of the initial predictions against continuous row vectors are precisely $g$ times the incoming vector. Use bounded incoming approximations and the same argument for the adjoint.

For each fixed $s$ the first vector with spare heat $e^{-sH_c/2}$ converges strongly. In detail the [whole-interval approximation (27)–(29)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors) and [its history version](../../Working/YM4_History_RG.md#returning-a-bounded-wilson-history-through-a-reached-mesh) give norm precompactness of the sandwiches of bounded histories in one fixed window. Pad to fixed endpoints by the unused heats, or keep a small positive spare heat at each end and pass by strong continuity on the fixed input. Approximate an arbitrary fixed input by a heated one. To include $\widetilde A$ after $Y_h^*$ first approximate $\widetilde A$ in norm by operators of bounded energy transfer, using convolutions with a real-time approximate identity of compact Fourier support. With transfer bound $L$, output below $N$ uses only input below $N+L$ and the heated output above $N$ is uniformly negligible as $N$ increases. This proves the claimed strong convergence. The multiplier $h^{-1/2} e^{-(s/2-h)H_c}(1-e^{-hH_c})^{1/2}$ converges in norm to $H_c^{1/2}e^{-sH_c/2}$. Pair the strong and weak limits. By (6) the normalised difference at the origin is within $Cs\|A\|$ of this result. Let $s$ decrease to obtain (8).

## The two operator orders with joint conditioning at physical times

Use the hypotheses and the observation fields of (2)–(3). Write $X=\widetilde A_\chi$ on $\mathcal H_c$. Neither the input nor the two external vectors need have real columns in the following identity. For two bounded-generator external packets $u,v$ on the common inner side of the cuts as in [the proof of (43)](../../Working/YM4_Two_Row_Currents.md#a-second-norm-version-with-a-choice-of-representatives) put
$$
           D_h^0=\overline{(X u)_0}v_h-\bar u_0(Xv)_h,\qquad
                 R_h=D_h^0-(D_h^0)^\theta .
$$
Here $\theta$ exchanges the two ends, without conjugating. At physical times, with the full selection limits preceding $h\downarrow0$,
$$
              \frac1h\left\|
                 \mathbb E[R_h\mid\mathcal D_h]\right\|_2^2
                    \longrightarrow0 .                          \tag{9}
$$
The proof for $D_h^0$ uses the given schedule and the proof for the reversed term uses the reflected schedule, each with the original spacing bound. The conditioning in (9) uses just the given schedule, so no spacing estimate on their union is needed. On arbitrary pairs of physical form vectors one has $\|\mathbb E[R_h\mid\mathcal D_h]\|_1=o(\sqrt h)$.

Here are details of the first assertion. For any joint table $L$ of bound one,
$$
                 |\mathbb E[D_h^0 L]|\le C_{u,v,A,\chi}h ,
$$
and this is $o(h)$ if $\|L\|_2\to0$. Use the two translated external packets in the proof of (2). At the original position, conditioning beyond the end faces gives precisely the two terms of $D_h^0$. During the exterior displacement keep the external packets at their positions, taking the displacement neighbourhood smaller than their initial time clearances. Thus on the positive real interval for the first order the ordinary expectation has the row of $\widetilde A(t)u$ and the bounded upper packet for $v$. On the negative interval for the second order it has the row of $\widetilde A(t)v$ and the bounded lower packet for $u$. Both families of rows are compact in ordinary second norm for $t$ in the fixed time interval.

The displaced orders at $2h$ are joined by the same holomorphic insertion. Prefix and suffix sums have the same estimates since the bounded external packets can be retained with their respective factors. In a squared reflected probability use the supremum squared of that packet, and in a summed ordinary reading use its supremum. Interior commutation holds on the enlarged space. The horizontal bounds and the displacement derivatives for small tables follow by the clipping argument after (3) with those two compact families of rows. The finite-partition passage uses bounded positive-clearance approximants on the sides containing the two operated columns, keeping the opposite bounded packets. This proves both estimates. For the reversed term interchange the packets and take the conjugate order, or apply reflection to the table.

The sum of the squared $|R_h|$ over a fixed time interval is uniformly integrable by the physical-step version of (43) and the two product differences, exactly as in the several-direction argument there. Clip the conditional prediction in (9) at a fixed height. Its norm tends to zero by the same estimate, so the $o(h)$ assertion applies. Remove the clip by conditional Jensen and uniform integrability. This proves (9) for the full joint prediction without dividing by any label probabilities.

Finally the first-norm assertion passes to form vectors by the two-term bound (39) at physical step $h$, applied against arbitrary bounded joint readings, and the continuity of $X$ in the form norm. The core for several directions uses the small-box argument in the two-row calculation. This proof does not exchange the limits in (9) with the microscopic time step.
