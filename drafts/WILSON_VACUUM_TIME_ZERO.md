# An averaged time-zero square in the Wilson vacuum net

We use the [microscopic path estimate](AVERAGED_WILSON_PATHS.md#contractible-rectangles), the [reconstruction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L171) and the actual [assigned double cones](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1317). The assertion is about the vacuum representation of each ergodic Wilson state. It does not use cyclicity of a candidate family of time-zero multiplication operators.

Use the adjoint character and $\Lambda_*>2$ in the Wilson comparison. Let $C$ be a sufficiently small native spatial square. We use the same small-square tests as [the reconstruction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L132). Take a ball of radius $r$ strictly containing the square, using space translation to centre it at zero, and a double cone $O$ strictly containing $\overline O_{2r}$. A small additional support margin is understood. Write $T(s)=e^{-sH}$, and use $\Omega$ for the normalised vacuum in an ergodic representation.

**Theorem.** For sufficiently small transverse ranges $\delta>0$ there is a closed symmetric operator $B_\delta$ affiliated with $M(O)$ with $\Omega$ in its domain. Its vacuum vector is obtained from the averaged spatial graphs of [Theorem 3](AVERAGED_WILSON_PATHS.md#L274) without a remaining time smearing. For a fixed nonzero real $c_C$, using the same extraction for the coefficients, and every $t>0$,
$$
                 T(t) B_\delta\Omega
                         \longrightarrow c_C [\tau_t C]           \tag{1}
$$
as $\delta\downarrow0$. The convergence is in norm. Here $[\tau_t C]$ is the original positive-time vector at the recorded physical level of $C$. In particular $B_\delta\Omega$ is nonconstant for sufficiently small $\delta$ when $C$ has a nonzero vacuum excitation. There is no assertion of a vector for the limiting sharp square at time zero.

The proof has three issues. The auxiliary and physical coefficients of each approximating polygon must be compared in both directions. Positive-time comparisons must be uniform enough to permit time smearing in the reconstructed net. The last time-zero limit must be bounded in the individual vacuum, including at a non-atomic character of the ground-space algebra.

## Comparing the two normalisations on a fixed polygon

Let $P$ be any fixed admitted native simple coordinate polygon with the adjoint character. Choose a fine compatible stop aligning every corner, and the ordinary straight hierarchy. Denote by $N_K(P)$ the physical divisor at its recorded level and by $D_K(P)$ the straight auxiliary one on a fixed sufficiently large working cube. Then
$$
              0<c_P\le |N_K(P)/D_K(P)|\le C_P<\infty            \tag{2}
$$
on sufficiently late cutoffs. The constants here may depend on the **whole** polygon. No uniform estimate in the number of corners is claimed.

The lower bound follows from [the comparison of straight and native factors](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L681). For the other direction first take two small native squares of different side lengths with the same character, at admissible levels and aligned on the same sufficiently fine stop. Each has a strictly positive reflected pair at a fixed positive compatible time distance in the periodic limit. This follows for both squares from the [small-square differences](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L132) by taking them sufficiently small. Take a common sufficiently large fixed periodic cube from the sequence so the two pairs are bounded below there, in physical division, on late cutoffs. The corresponding pairs with auxiliary division are bounded by the open comparison at a fixed stop for disjoint loops. Their two factors have the same modulus by the choice of aligned separations. Thus the upper bound holds for both squares. Changing the working period costs a bounded ratio at the fixed stop by [period comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397).

For a common aligned stop the log of the ratio of moduli has the form
$$
                  l(P)\,u_K+n(P)\,v_K+O_P(1),
$$
where $l(P)$ is the number of unit stop intervals and $n(P)$ the number of right-angle turns. Indeed the auxiliary count follows by [whole-interval restriction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L622). A single straight interval and every straight join have common values by lattice shifts and signed permutations, as do the right-angle joins. Passages through the opposite orientation are equivalent by reversal. The physical count follows from [the perimeter and corner identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3529) after a bounded change to a common level. If the recorded level has to be increased, the number of steps and their counts are fixed for that polygon. We use the reflected and rotated tie conventions of the comparison. On native coordinate edges there are no diagonal rounding choices in the microscopic word. The two squares have different $l$ and both have $n=4$, so the coefficient matrix is nonsingular. This bounds $u_K,v_K$ and proves (2). Continuing the straight iteration through any fixed finite number of further admissible grouping steps only changes the constants. For the real adjoint character the divisors are real by the conjugate-character identities. One may equally use conjugate pairs and their real parts.

## Native approximations to the random paths

We detail a choice to keep the chord–arc bound within the allowed range. Choose a large integer $D_0$, then choose the Lipschitz bound in the [path construction](AVERAGED_WILSON_PATHS.md#construction) sufficiently small depending on $D_0$ and $\Lambda_*-2$. The normalisation of the random amplitudes can be decreased without changing the exponents in that construction. The endpoints and any additional pins have fixed planar projection, with one common random height.

On a mesh $a_p$ sample the transverse coordinates at distances $D_0 a_p$ on each arm, rounding to nearest sites. For convenience take $D_0$ a power of $L$ and use sufficiently late $p$. Between samples traverse the longitudinal distance and make the at most two transverse unit changes at separated internal positions, near one third and two thirds of the interval. The changes have size at most one site in each direction by the slope bound. At the first and last sample one may enforce the rounded corner value throughout the first and last sampling intervals. In particular do this for the height. The resulting discrepancy at the next sample is still less than one mesh before rounding by the smaller slope bound. This prevents a transverse jump next to a turn even on a rounding tie. All transverse steps are separated along their side by at least $D_0a_p/4$. The same convention is available at the optional pins. The paths converge uniformly to the sampled graphs.

Here are checks on admissibility. On one side an arc with longitudinal length $d$ has length at most $d+4d/D_0+2a_p$. If the additive error matters, use that an arc containing at most one transverse step has chord–arc ratio at most two. An arc with two steps has $d\ge D_0a_p/4$. At adjacent sides let $d$ be the larger distance along the original axes from the turn. For $d<D_0a_p/2$ both paths are straight there. Otherwise the path through the turn has length at most $(2+C/D_0)d$ and the chord is at least $(1-C/D_0)d$, by counting the steps from the turn. These inequalities also exclude a repeated site on incident arms. On opposite sides the shorter connection has length at most half the perimeter, and the chord is at least the original side length minus twice the tube width including rounding. Thus for sufficiently large $D_0$, small range and fine $p$ the ratio is at most $\Lambda_*$. Nonincident sides stay disjoint. Record each polygon at a sufficiently high physical level as permitted by [the ensemble definition](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L379).

Use its exact native fine word. Above the grid $a_p$ in resolution retain every true corner, subdividing the coordinate sides on each finer grid. At coarser resolutions group by the original longitudinal coordinate. Assign a transverse step at a subdivision to one neighbour consistently. This gives nested intervals of bounded length in their own grid units and bounded rounding error, and at the change of convention at most $CM$ child slots in a bin. Indeed each longitudinal unit contributes one forward step and at most two transverse changes. Nonincident bins have the same separation estimate, by projection on each arm and the angle estimate near a true turn. Hence the straight iteration works uniformly. On a fixed finer stop aligning the corners of this **fixed** staircase it is the ordinary native comparison, so (2) applies also to the resulting division through $a_0$. 

For fixed $p$ there are finitely many polygons and subdivision records in the compact tube. Use one common subsequence for the nonzero limiting real ratios $N_K/D_K$ for all these records and for the straight square, with the auxiliary factors computed on a **fixed working cube** of side $2b$ as below. This is a countable extraction. The grids, block ratio and initial smallness choices use the same bounded geometry, with the physical levels of the individual polygons increased as needed. The existing physical correlations keep their limits on this further subsequence. For a sampled graph the endpoints on every fixed finite set of coarse grids agree eventually with those of its approximants after rounding, outside a null set. Away from the pins this follows from the two-dimensional density bound used in the path estimate. At the pins and vertices use the fixed native planar coordinates and the continuous height law. The same holds simultaneously on the countable grids. The finitely many exact projected ties can also use their common convention.

Write $Y_p$ for the finite real combination of native Wilson forms obtained by averaging these polygons with the extracted ratios. Thus the actual lattice representative of the combination can use its auxiliary divisions on the working cube. The numerical coefficients at fixed $p$ converge, and replacing them by their limits in a fixed separated correlation costs $o_K(1)$ by the fixed-list bounds. All estimates on varying $p$ below are for the **auxiliary** representatives, before any termwise division comparison between different polygons.

## Uniform control in each ergodic vacuum

Take a large comparison cell with the paths strictly inside and an interior reference time $t_0$ aligned with $a_0$, at distance at least $b/3$ from the two time faces. Use the period $2b$ in all four directions for the working cube. For any fixed test $F$ formed from a finite linear combination of lists, the [ground-space norm estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1584) and [shortening](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1532) give
$$
          \sup_{\xi\in\Xi}|\mathcal W_\xi(F)|
                           \leq C_b\limsup_K Q_K(F_K) .           \tag{3}
$$
The pressure constant does not depend on the list. We use this for fixed $p$ or fixed pairs of approximations **before** passing to the path limit. For native combined tests one may pass to a common recorded mesh for the geometry without changing the prescribed products of the individual normalisations. This follows also directly by applying the time-row proof of (3) with the prescribed scalar multiples.

### A fixed positive heat

For $0<t<b/12$ on the dense compatible grid let $v_p(t)=[\tau_t Y_p]$ in the given representation. The translations of the two factors in its norm square can be placed at $t_0-t,t_0+t$. We claim these vectors are Cauchy for fixed $t$ and the bound is uniform in $\xi$.

In (3) use the reflected pair for the square of a difference. In the working cube first expand the sixteen copies, integrating the finitely many independent path parameters in the product. Use a common stop fine enough for the two time positions, the time gaps and the other cell margins. Its numerical factors on the fine part agree with the translated individual ones. The coarser portion between this stop and $a_0$ has boundedly many grids and slots at fixed $t$. Its individual factors stay bounded with bounded inverses. If a time translation does not align on those coarser grids, retain exactly the original numerical values in the untranslated reference position.

For any fixed number $k$ of grids before this common stop, use the bare restarts of [the two-input comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3395). For almost all samples these restart words for the two approximations are identical when both approximation indices are sufficiently large. The change from the continued to the restarted divided expectation costs $C_t q^k$. For the finitely many coarser numerical factors use the same comparison on the untranslated single paths and their own stops. This bounds the error there by $C'_t q^k$ after fixing the number of coarser grids. These are bounds on a fixed quotient with fixed time gap, uniform in the fine geometry by the packing estimates. The terms with identical restarts cancel in the difference. One may couple the two choices at each occurrence by using the same underlying random graph before expansion. Bounded convergence for the rounding decisions and then $k\to\infty$ prove the claim.

Denote the norm limit by $v_\delta(t)$. It satisfies $T(s)v_\delta(t)=v_\delta(t+s)$ on the compatible times in range and therefore has the unique continuous extension to all $t>0$ by the semigroup law. At any fixed compatible $t$, the same cancellation as $\delta\downarrow0$ gives
$$
                        v_\delta(t)\to c_C[\tau_t C].
$$
At each fixed restart the square itself is on its native sites and the small graphs round to those sites. The constant $c_C$ is the extracted ratio for the straight reference with its prescribed subdivision. To obtain convergence at an arbitrary larger time use the heat contraction.

### The common bound down to time zero

We need a bound on $v_\delta(t)$ independent of $t$ at fixed $\delta$. Here the order of operations is important. The corresponding bound for the individual unsmeared staircases would be false.

On the working cube use the actual microscopic graph average $Y_K$ of [Theorem 3](AVERAGED_WILSON_PATHS.md#L274), with its reference factors at $t_0$. At each fixed positive $t$ the reflected cell norm of the difference between the two-time product of $Y_p$ and that of $Y_K$ tends to zero in the order $K$, then $p$. This is the identical-restart argument just given, with one input already the full microscopic path. It involves no square of an individual unsmeared staircase at coincident time. Consequently (3) bounds $\|v_\delta(t)\|^2$ by $C_b$ times the upper limit of
$$
              Q_K(\overline{Y_K(t_0-t)}\,Y_K(t_0+t)).
$$
Here $Y_K(u)$ denotes a literal translate of the microscopic function, carrying its scalar coefficients with it. By Cauchy–Schwarz on the full reflected product, this is at most the geometric mean of $Q_K(|Y_K(u)|^2)$ at the two positions.

We check that a nonaligned time position costs only a fixed constant. Write $S$ for the time transfer in vacuum units and $B$ for multiplication by the eight spatially reflected copies of $|Y_K|^2$ on a single row. For $b/4<u<3b/4$ the sixteenth power of the latter norm is
$$
          \operatorname{Tr}( S(2u) B S(2b-2u)B )
                           / \operatorname{Tr} S(2b).
$$
Both gaps can be reduced to $b/L$ (or a fixed smaller compatible length) for an upper bound. For a self-adjoint $B$ this follows by expanding in energy eigenvectors, with nonnegative coefficients $|B_{ij}|^2$. At each cutoff $B$ is bounded. Restore the denominator at the shortened period $2b/L$ at bounded cost by the fixed-section shorter heat trace. The two row positions can now be chosen aligned with the stop by a common time translation, choosing $a_0$ sufficiently fine initially. The change of working period in the individual factors costs a bounded log by [the period comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397). This uses the count of $O(M^i)$ slots times $C e^{-c M^i}$ on the $i$-th finer grid.

On this fixed box use the triangle inequality of the reflected root **before** averaging the two paths of $|Y_K|^2$. For each pair this gives one array of the same two samples, reflected in the cell faces. The [through-index subdivision](AVERAGED_WILSON_PATHS.md#L309) of the rectangle proof starts on exactly such an array. One subdivides the original cell and repeats the subdivision by reflection. Each through estimate then has the other copies in the repeated array, each turn uses the same two heights, and the two time faces have a fixed separation. The changed, fixed aspect ratio only affects initial scales. At late levels all shortening periods used in (9)–(10) of that proof divide the corresponding sides, which are twice fixed powers of $L$ in the lattice units. Thus the bound on the root is integrable in the two paths by (13) there, uniformly in the microscopic mesh. This proves
$$
             \sup_{\xi\in\Xi}\sup_{t>0}\|v_\delta(t)\|\le C_\delta .
                                                                    \tag{4}
$$
For $s,t>0$ their inner product is $\|v_\delta((s+t)/2)\|^2$. Monotonicity and (4) give a norm limit $v_\delta$ at zero, with $T(t)v_\delta=v_\delta(t)$.

## The local real space

The remaining issue is that the positive-time vector need not be created by an operator in the assigned double cone just from (4). We pass through real-time smearing for this step. Put
$$
           K(O)=\overline{\{A\Omega\mid A=A^*\in M(O)\}}^{\,\mathbb R}.
$$
Every $Y_p$ smeared with a real allowed Gevrey function supported sufficiently close to zero has its vacuum vector in $K(O)$. The polygonal assignments fit by the original strict margins for all late $p$. Each field is affiliated by the definition through its graph. On the common domain the adjoint agrees with the conjugate insertion, here the same one. The bounded self-adjoint real parts of $S(1+S^*S/n)^{-1}$ for the graph closure $S$ approximate the vector, by polar decomposition. Take the indicated finite real combinations.

To pass to the path limit at fixed smear we give a uniform energy majorant. For compatible separations $t$ tending to zero geometrically, the individual staircases with the given auxiliary division satisfy
$$
                  \log(1+\|v_p(t)\|)
                       \le C t^{-4}(1+|\log t|) .                \tag{5}
$$
Here one can bound the average by bounding each staircase, and the constant does not depend on $p$. Indeed use (3) on the two-time product and take a common stop of mesh comparable with a sufficiently small fixed multiple of $t$. The number of retained sites is $O(t^{-4})$ in the fixed working cube and the slot count $O(t^{-1})$. The common density and marked coefficient majorants cost $\exp(C t^{-4})$ after the extensive subtraction, by [the same absolute estimate as in the width proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1287). No short-distance bound on a pair of traces as pointwise functions is being used. A ball of radius $c(1+X)^{-1/2}$ per link gives the lower mass $\exp(-C t^{-4}(1+\log(2+X)))$. The strength satisfies $X=O(1+|\log t|)$. Restoring the coarser factors costs at most $\exp(C/t)$ by the geometric slot count. These estimates prove (5), including times finer than the staircase mesh by the retained corner subdivision.

Let $P_j=1_{[j,j+1)}(H)$. On each fixed energy block the sharp column is defined by $P_j e^{tH}v_p(t)$, independent of $t>0$. It converges to $P_j v_\delta$ by the fixed-positive-time comparison. Taking $t$ comparable to $(2+j)^{-1/5}$ in (5) bounds its norm by
$$
                   C\exp\big(C(2+j)^{4/5}\log(2+j)\big).
$$
Choose an allowed real Gevrey time test $f$ with Fourier decay $\exp(-c |E|^\beta)$ for $4/5<\beta<1$, increasing $\beta$ also beyond the exponent required in [the field construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1292). The block majorant is then summable after multiplication by $\widehat f$. Hence $\widehat f(H)v_\delta\in K(O)$. Send a real Gevrey approximate identity to zero to obtain $v_\delta\in K(O)$.

Finally $\Omega$ is cyclic for $M(O)'$ by the spacelike wedge argument of [Proposition 4](FACTORIALITY_4D.md#wedges-of-the-wilson-net). For $A'\in M(O)'$ define $B_0 A'\Omega=A' v_\delta$. This is well defined because $v_\delta$ is a norm limit of $A_n\Omega$ with bounded self-adjoint $A_n\in M(O)$, so $A'\Omega=0$ implies $A' v_\delta=0$. On this dense domain $B_0$ is symmetric by the same approximation. Every commutant unitary preserves the domain and intertwines $B_0$. Thus its closure $B_\delta$ is symmetric and affiliated with $M(O)$ and has the required vacuum vector. Equation (1) was proved at the fixed positive heat. This finishes the proof.

## Scope

The construction gives an affiliated operator with a time-zero vacuum vector, without asserting essential self-adjointness. It does not turn an arbitrary trivalent endpoint reading into an assigned Wilson generator. The [two-sided measurement result](ADJOINT_TIME_FACE.md) uses the full time-face law, and the real-space argument here uses only admitted simple polygonal loops in the assigned net. Transferring the cut through that distinction still requires control of the endpoint readings.
