# A longer reflected interval for separated Wilson paths

We use the straight scalar and marked histories, in particular the [uniform weak-prefix rate and the lower bound on the strength](../../../MICROSCOPIC_WILSON_LOCALISATION.md) and the [through-index reflection comparison](../../../AVERAGED_WILSON_PATHS.md#A-separated-pair-on-a-reflected-array). At a fine level of index $j$ the error per separated through interval in (10) of that comparison can be taken to be
$$
                              C(1+j)^{-7/10}.                     \tag{1}
$$
The index here is the absolute mesh exponent, up to the fixed linear conversion for grouped steps. The assertion applies to a fixed bounded number of through lines with the same mutual separation in the cell and the corresponding bounded joint packing constants. We give the estimate on failed arrays responsible for the change in exponent.

Use the ordinary periodic physical cube containing the array, and shorten to cell counts
$$
             n_\parallel\asymp j^{71/100},\qquad
             n_\perp\asymp j^{18/100}
$$
along the through direction and each of the three other directions. Choose even compatible powers as in the cited calculation. At the stop a fixed number of grids finer than the leaf the transverse section has $A\le C j^{54/100}$ sites and the axial period $N\asymp j^{71/100}$. The volume $V=N A$ is $O(j^{5/4})$. We take the counts in each direction up to the same fixed multipliers as the through comparison, with every transverse period dividing the lengths used below. Only the prefix to this stop is used. The coordinate folds for the scalar and marked bounds fit here: the required marked radii are $O(\log(2+X_*))$ in the corresponding step and the shortest period grows at least geometrically going up the prefix. The common period divisor is comparable to the shortest side. In particular the alternative whole-quotient fold for periods shorter than the repair radius never occurs. The other quotient estimates in this use of the straight prefix use ball counts on the cover and exponential tails in the shortest period, just as for the shortened array. We are not using a uniform limiting finite-section theorem as the aspect ratio grows.

Let $X$ be the strength at the stop. Thus $j/(\log j)^C\lesssim X\lesssim j$ and the same lower estimate holds throughout the prefix. Remove the common volume factor from the density. Write $Z_N$ for the reduced empty mass, $H$ for the nonnegative classical energy in units of $X$, and $P$ for the ordinary correction including finite terms. We use the convention of [the density formula](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2206). At a fixed field let $k$ be the number of mandatory plaquette labels.

## Bounding the marked integrand

After division, the absolute marked integrand for **normalised** traces is bounded by
$$
           \exp\{-X H-P+C V\theta_j-\lambda X k\},\qquad
                   \theta_j=(\log(2+j))^C/j ,                     \tag{2}
$$
with a reduced $\lambda>0$, allowing an absolute constant. Here and below take the real part of $P$ if needed. For $k=0$ retain the exact scalar density in (2). We spell out the use at $k>0$. The regular marked error in incidence is $O(\theta_j)$ by [the proof of Lemma 3](../../../MICROSCOPIC_WILSON_LOCALISATION.md#the-division-factors) with the logarithmic repair radius. Sum first over the error records. For the unused slots take the summed deterministic singleton at each slot, using the contraction for the run products. At distance greater than $C_0(\log j)^2$ from all failures this singleton has norm at most $1+O(j^{-D})$ for arbitrarily large fixed $D$. Indeed a passing fold agrees on all shorter supports, and on that field the deterministic singleton is unitary. The exponential tails pay the difference. Even if only the bounded incidence estimate is used on the slots near failures, there are at most $C k(1+\log j)^8$ such slots by packing. The mixed records with failure labels retain the positive exponential label weight before extraction, and the sum over a fixed assigned label with the weight retained has bounded incidence. Equivalently sum absolute values in the disjoint-label exponential after taking out that price, paying at most $\exp(C k)$ from the possible label roots. The above polynomial logarithmic losses per failure fit in half the price. This proves (2). The scalar with its mandatory labels cannot be replaced by the passing scalar in the denominator.

We use the small passing ball bound $\log Z_N\ge-C V\log(2+j)$. Contributions with $k>0$ and $H>j^{27/100}$ are therefore negligible even by the full-volume estimate, since $|P|\le C V$ and $X j^{27/100}\gg V\log j$. On the remaining part we retain the mass in the long passing portions of the box.

## Choosing the longitudinal cuts

Take $D$ a compatible power of the lattice ratio with $D\asymp j^{36/100}$, dividing $N$, with $2D$ a multiple of each transverse period. Put $l=\lceil C_1(1+\log j)^2\rceil$. A passing neighbourhood of radius $l$ has the [local lower estimate on the defect squares](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1949)
$$
             f_p^2\le C\sum_{|z-p|\le c_1} e_z+O(e^{-c l}),       \tag{3}
$$
where $e_z$ are the nonnegative summands of $H$ and $f_p$ is the plaquette distance to identity. Indeed fold the neighbourhood to a completely weak field, use the stated lower estimate and [matching of the gated energies on a passing box](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2573). On a weak field the reverse local upper bound for the energy at a root is a summable exponential convolution of squared plaquette distances, by the convolution estimate and Cauchy–Schwarz. These statements concern the positive energy before moving any divergences between cells. The straight rules respect axial reflection. One can also distribute the nonnegative densities symmetrically between reflected owners, retaining (3), the upper bound and matching. For the ordinary correction use the analogous averaging of the rooted expressions with their reflected copies. This preserves the scalar expression by reflection symmetry of the straight history, with the failure set transported as well.

Translate the grid of sections of spacing $D$ by a uniform integer modulo $D$. Discard all segments of length $D$ within distance $D$ of a failure, paying at most $C k$ segments. For retained segments, sum the squares of all plaquette distances within $10l$ of their two ends, counting also available plaquettes across the ends. By (3) the average of this sum over the choice of shift is at most
$$
               C(l/D)\big(j^{27/100}+V e^{-cl}\big)=o(1).        \tag{4}
$$
Indeed only plaquettes with a passing $l$ enlargement occur, each with probability at most $C l/D$. Choose one shift attaining this bound. In particular every retained end has all these plaquettes strictly inside the weak neighbourhood for large $j$. The number of shifts and choices of discarded segments for a specified failure set costs at most $D\,2^{N/D}$, which is $\exp(o(X))$. This permits using the choice under the integral.

## Integrating a passing portion

For precision, write a retained segment as the links at levels $0,\ldots,D$ with all normal links starting at $0,\ldots,D-1$. A transverse section at either end can be shared by two such segments. We bound the integral uniformly in the fixed transverse links of both end sections. Keep the energy on roots at distance at least $3l$ from either end, truncating supports at $l$. Keep the corresponding ordinary correction. The total log truncation error is $O((X+1)V e^{-c l})=o(1)$ including period corrections. The omitted classical densities are nonnegative. The omitted correction costs $C A l$ per end and $C A D$ per discarded segment. This uses the real gated energies before truncation.

Denote the resulting integral over the interior of a retained segment by $I$. Restrict to passing fields there and let $q$ bound the sum of squared plaquette defects on its own two $10l$ end regions. For $q$ bounded by the right side of (4) with a harmless rounding error,
$$
          I\le Z_{2D}^{1/2}
               \exp(C X q+C A l+C A\log j+o(1)),                \tag{5}
$$
where $Z_{2D}$ uses the same transverse sizes and the same prefix. To see this, take two independent interior integrations with these end values and reflect one in the axial coordinate, identifying the two shared end sections. The normal links on the two sides of a join are separate. No plaquette uses the interiors of both at once. In the periodic box integrate each of the two shared transverse sections over a product of balls of radius $j^{-10}$ about the fixed values. Their combined Haar cost is at most $C A\log j$ in the log. All resulting fields pass: only seam plaquettes change at these sections and their defects are small by (4). The truncated interior energies and corrections are unchanged, using reflection of the second copy. The positive energy on the remaining end zones is at most $C q+C A l j^{-20}+C V e^{-c l}$ by the weak convolution estimate, and their ordinary log correction costs $C A l$. This gives a lower bound on the empty integral by the square of the restricted interior integral with precisely the indicated costs. It proves (5) without a choice of a path between transverse holonomies.

When applying (5) sort each end energy into intervals of length $j^{-4}$ and take the upper endpoints. The number of choices costs $O((N/D)\log j)$ in the log. The sum of these upper endpoints remains $o(1)$ by (4). The bounds are uniform in the shared links, so they can be integrated last. In particular the restriction on their Haar volume is paid only for the comparison with $Z_{2D}$.

The pressure comparison used for (9) of the through-interval argument yields
$$
       \frac{1}{2D A}\log Z_{2D}-\frac{1}{N A}\log Z_N
                      \le C\log(2+j)/n_\perp^4 .                 \tag{6}
$$
The common volume factors cancel. Shortening to the cube of the shortest side is an upper bound, and the loss to the longer periods is estimated by enlarging cubes successively. One can enlarge the axial and transverse periods of the larger rectangle first to a common divisible cube for the lower bound. The compatible powers ensure divisibility. This calculation uses pressure of the original positive integral. A missing segment in restoring the full-volume log can cost at most $C A D\log j$ from the lower mass bound.

Summing the costs in (4)–(6) leaves, in addition to $\log Z_N$,
$$
      o(X)+C k A D\log j
          + C (N/D) A (l+\log j)+ C V\log j/n_\perp^4
                 = o(X)+ k\,o(X).
$$
In fact $AD=O(j^{90/100})$, $V/D=O(j^{89/100})$ and $V/n_\perp^4=O(j^{53/100})$. The factor for specifying a failed set of size $k$ is at most $(C V)^k$, also within this allowance. These bounds include the case of no retained segment. The term $C V\theta_j$ in (2) is $o(X)$. Keeping half the remaining failure price proves that the absolute contribution of all nonempty failed sets divided by $Z_N$ is at most $C e^{-c X}$.

On the passing field the original marked bound is $\exp(C\theta_j V)$ times the passing scalar density. Take the array root, restore the ordinary colour traces and use the same pressure and end-join comparison as in (10) of the through calculation. The total log cost beyond the prescribed divisions and half joins, per cell, is at most
$$
          C\left(\theta_j+\frac{\log(2+j)}{n_\perp^4}
                                      +\frac1{n_\parallel}\right),
$$
which proves (1). The argument uses the prescribed number of through colour indices at every face. In particular it does not charge an ordinary trace at each newly inserted cut.

## Joins when the starting spread is small

Use a straight hierarchy with the block ratio $M$ large enough for the two derivative estimates of [the mixed variation](../../../AVERAGED_WILSON_PATHS.md#contraction-of-a-mixed-variation). Take a starting width $a$ at absolute grid index $j$, and number the successive finer grids by $k\ge0$. Use the two velocity series and masks of that proof starting at width $a$, with $\gamma=13/25$, so the flattening uses $1+k$ rather than $1+j+k$. A join on relative grid $l$ has the alternating log error
$$
                              C(1+j+l)^{-7/10}.                   \tag{7}
$$
In fact the centring of the comparison grid uses the small-cube bound at the **absolute** strength, costing $C(\log(2+j+l))^C/(1+j+l)$ as there. On the centred grid at level $k\ge l+C\log(2+l)$ restart at $k+p$ with
$p=\lfloor(49/100)\log_M(2+k)\rfloor$. The variation of the two arms near the seam is $O(a M^{-k}(1+k)^{-13/25}\log(2+k))$, which is $o(a M^{-k-p})$ as required. Enlarge the finitely many initial exceptions uniformly. The proof of Lemma 2 there uses only this agreement at restart, the two contractions $M^{-4/5},M^{-3/2}$, and the marked incidence/source cost. The latter now uses the absolute rate $\theta_{j+k}$. Thus the individual alternating charge is at most
$$
              C\theta_{j+k} (2+k)^{-147/200}.
$$
Its sum for $k\ge l$ is bounded by (7) by splitting at $k=j+l+1$. The first and last omitted logarithmic numbers of levels cost at most $C(\log(2+j+l))^C/(1+j+l)$, using the actual last index for the last ones. This also proves the version starting at any later relative level. The same masks and corner interpolation give the required flattening at the turns of the averaged constructions.

## A fourth moment with a growing number of starting intervals

Consider one simple spatial polygon with a fixed bounded number of coordinate edges, at one fixed time. Suppose distinct vertex levels in a coordinate are separated by at least $20a$, and nonincident pieces by at least that distance. Use the displacement law of [the polygon reading](YM4_Polygon_Rows.md#a-law-of-paths-in-three-spatial-directions), starting on the width $a$ with spread a fixed sufficiently small fraction of $a$. Take the two transverse series on each original arm, independent between arms, with the corner displacements there. In units of $a$ the total length is $N$. Use straight auxiliary divisions through the starting mesh. Call the averaged trace $Y$, with the same divisions on each transported or reflected sample. Then on the fixed comparison cube
$$
                 \mathbb E|Y|^4\le C\exp(C N(1+j)^{-7/10}).       \tag{8}
$$
One may also use the additional divisions up to an earlier common mesh with comparable absolute index if the coarsened slots still have the uniform packing and the sum of their counts is $O(N)$. This costs at most $C N\theta_j$ in the logarithm. In particular this is uniform for $N\le C j^{69/100}$.

Here are details for the additional samples and the length dependence. Expand using four independent samples of the path law. Work with the absolute value of the **integral for a fixed tuple of samples**, retaining the signs of the integrand. Subdivide through intervals until the minimum of all six pair distances exceeds the interval length or the microscopic stopping rule applies. Use the corresponding minimum of corner height differences for the turn cells. In a through interval of width $w$ the slope bounds and the parent rule still give bounded differences between neighbouring stopping indices, using the minimum distance at their common endpoint. For the separated pieces different pairs need not all remain within $O(w)$ of one another. Tile the transverse directions with cells of side $C_0 w$ for a sufficiently large fixed compatible power, choosing the origin on the $w$ grid to avoid the four projected paths by at least $w$ in each coordinate. Such an offset exists by the fixed number and slope bound. The trace Hölder step in each transverse direction gives the product of the roots for the occupied cells exactly as for a single occupied cell. Each has at most four lines, separated within it, with no through index crossing a transverse face. Use (1) on each. The microscopic stopping case uses unitarity with the same bound on the number of indices.

At a turn make the cuts through its arms as in [the subdivision through turns](../../../AVERAGED_WILSON_PATHS.md#subdividing-through-the-turns), keeping all the copies of the turn in the same column until the minimum height rule stops. At the stop use transverse cells in the remaining normal coordinate as just described. The linear separation from the turn and the two small slopes give the required clearance of every pair of arcs at this final stop. The ordinary trace cost at this last turn is bounded per original vertex, independent of the stopping level. The through charges from subdividing a corner are bounded by the sum of the corresponding six two-height charges, since every retained corner level has some pair still close. The end joins in the entire calculation are charged per arm by (7). This procedure cuts only at the original longitudinal faces and their descendants. Coarser omitted factors are distributed to leaves with the geometric weights of (11) there. Thus the exponent beyond a fixed constant is bounded by a constant times the sum over arms and pairs of the ordinary occupation charges with weights $(1+j+k)^{-7/10}$, plus the fixed number of corner charges.

To check the expectation of these charges, divide a long arm into units of the starting mesh. Condition on the corner parameters and on the other sample in a pair. On units at distance at least two from the ends the one-unit charge $Z$ satisfies
$$
       \mathbb E e^{pZ}\le C_p,\qquad
             \|Z\|_2\le C(1+j)^{-7/10}
$$
uniformly in the given parameters for every fixed $p$. The first assertion is the [occupation recursion (5)](../../../AVERAGED_WILSON_PATHS.md#exponential-summation) with the larger starting denominator, or its proof on a bounded number of initial cells. Indeed the affine small-interval bound is uniform in the deterministic target. For the second assertion change the radius $aM^{-k}$ to the comparable $aM^{-k'}(1+k')^{-\gamma}$ as after (11) there. For $k'$ large the second moment estimate in the proof of (5), starting at relative grid zero, bounds the second moment of the count on one unit by $C(1+k')^C M^{-k'}$. Sum the square roots with their weights, using bounded multiplicity of $k'$. This also applies to truncated series by stopping at the last available level with the fixed enlargement of the comparison radius. Consequently $\mathbb E e^{pZ}\le1+C_p(1+j)^{-7/10}$ by $e^{pZ}-1\le pZ e^{pZ}$ and Cauchy–Schwarz. Units with a fixed separating margin use disjoint series after conditioning. Colour by a bounded number of classes and apply Hölder across the classes. On the bounded number of end units use the [endpoint estimate (2)](YM4_Polygon_Rows.md#a-law-of-paths-in-three-spatial-directions) after scaling to starting units. Its constants are uniform in the long arm length: the interpolation denominator is bounded below by a constant times the arm length, its derivative is masked as there, and the small-interval proof uses only the distance to the nearer end. The endpoint log separations have exponential tails in starting units. The corner charges have sublinear powers of those same log separations. Hölder over the fixed collection of pairs, arms and turns gives (8). No bound on the fourth power of a single unaveraged divided contour has been used.
