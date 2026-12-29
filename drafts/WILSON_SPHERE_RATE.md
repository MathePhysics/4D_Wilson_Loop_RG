# Quantitative cut at a prescribed sphere

Use [the Wilson sphere cut](WILSON_SPHERE_CUT.md) in one ergodic vacuum. We sharpen its convergence estimate. The path range is fixed during this calculation. In particular no constant is claimed to be uniform as one passes back to the individual unsmeared planar square. Write $a_j=a_0 M^{-j}$ in the straight hierarchy. Use fixed length units throughout.

## Rate and its meaning

**Theorem 1.** One can choose the crossing averages $v$ in that note, and their approximations $v_r$, so that for $d_r=c_* a_r$ with fixed $c_*>0$,
$$
       v_r\in K(M_{R-d_r}\vee M_{R+d_r}'),\qquad
       \|v-v_r\|\le C_\epsilon a_r^{1-\epsilon}
                     \quad(0<\epsilon<1).                        \tag{1}
$$
In fact the approximants stay in the same real space with $d_r$ replaced by $d_r/2$ on time translation by $|t|<d_r/2$. For a central projection $p$ put $\xi=(p-\langle\Omega,p\Omega\rangle)\Omega$. Then
$$
          |\operatorname{Im}\langle\xi,e^{itH}v\rangle|
                   \le C_\epsilon\|\xi\|\, |t|^{1-\epsilon}        \tag{2}
$$
for small $|t|$. We also give the estimate with spatially separated time rows below.

Keep the original adjoint main contour, the fundamental end loops, the fixed $m,n,L_n$ and the actual scalar derivative of [the time-face proof](ADJOINT_TIME_FACE.md#L38), including the common tangential offsets. The following two points in the microscopic estimate matter for the rate.

1. A distinguished change of slots at one known interval contracts in the **total** norm. Its decay per step can be taken as $q_2=M^{-3/2}$ for sufficiently large $M$.
2. A difference is kept intact when forming the repeated reflected array. After the array is shortened, it gives a gain for **each** occurrence of that difference. A gain for just one occurrence before taking the root would not prove (1).

## The pin law

Besides the common uniform height $z$ use a second independent uniform displacement $u$ in a small fixed interval about zero, both intervals of positive length. Keep the projected corners at the same planar coordinates. In the notation of [the sphere geometry](WILSON_SPHERE_CUT.md#L26) prescribe the two crossings to have transverse coordinates
$$
                  (y_-,z)=(u,z),\qquad (y_+,z)=(2a+u,z).
$$
Put their longitudinal positions at $x_\pm=c_x+\sqrt{R^2-(y_\pm-a)^2-z^2}$. Thus the pins remain on the actual sphere. Between a corner and a pin interpolate the transverse change by the masked primitive, using the absolute grids and the actual longitudinal endpoints, and use the same independent endpoint series. At an interior point there is the same conditional density estimate as before. At the endpoints the transverse separations are at least the height separation. The difference in longitudinal pin positions is at most $\delta_0 D$ where
$$
                 D=\sqrt{(u-u')^2+(z-z')^2}
$$
for a pair of samples. The fixed $\delta_0$ can be chosen as small as required by decreasing the side of the square relative to $R$. The old corner positions are unchanged. The projected slopes are bounded by the same small constant. At a pin the estimates on a short segment now use the two actual parameter subintervals. For the moment bound split each overlap where an interval ends. If adjacent subintervals of the two samples have different order, the unmatched length is at most $\delta_0 D$ and the transverse separation there is at least $D/2$ by the slope bound. Their contribution to the exponent of (3) of the path note is bounded, since the sum of the inverse mesh lengths down to a fixed multiple of $D$ is $O(1/D)$. On the matched portions use exactly the endpoint estimate of [the one-bin proof](ADJOINT_TIME_FACE.md#L158). For the flattening estimate across an unaligned pin, every coarse-level derivative killed by the mask near a grid seam is killed on **both** pieces. The tail of the series has bounded amplitude on both sides and vanishes at the pin. Thus the same flattening estimate holds across the pin as well.

Use square bins in the two parameters $u,z$ of side $a_r$. Choose the two parameter ranges so that they are unions of whole bins on all sufficiently fine grids. Centre each opening template at the closest joining-grid site to the pin of the bin midpoint. Choose the allowed slope small enough, after $n$ is fixed, so the original transverse discrepancy at the outer attachment, at distance at most $(20n+2)a_r$, is $O(a_r)$. The change of longitudinal position in one bin is also $O(a_r)$. Thus the same adjustment and contact geometry applies with errors of at most a fixed number of mesh units. The earlier sphere argument supplies the clearance $c_*a_r$ even after the small motions of the ends. At fixed $r$ there are only finitely many templates for these positions.

Conditional on a bin, the estimate (6) in [the one-bin proof](ADJOINT_TIME_FACE.md#L119) and its [reflected version](WILSON_SPHERE_CUT.md#L50) hold with right side $\exp(o(r))$. Here is the detail for the old attachment height when the longitudinal endpoint is not constant. The old series on the parameter interval uses the absolute grids, omitting intervals crossing its ends. As the height varies this can change the list of active terms at the attachment. To count a small transverse difference at a fixed attachment we need a concentration estimate independent of this dependence. The attachment is at a **fixed grid point of the template for the bin**, at distance at least $10n a_r$ from either end of its old parameter piece. At level $r$ choose a cell containing that point in its middle half, using the shifted grid if necessary. This entire cell and all its descendants are retained for every height of this bin. Its variable affects the value by the affine coefficient of [(4) of the path note](AVERAGED_WILSON_PATHS.md#L75). One can reveal the ancestors also on omitted intervals, since they define the bounded velocity multipliers before restricting the series. The coefficient has modulus at least $c a_r$. Conditional on the height and the second sample, a disk of radius $v$ costs at most $C(1+r)^\gamma v/a_r$ by the one-coordinate bound. Thus the excess of the corresponding last close index over $r+C\log(2+r)$ has an exponential tail. This replaces the use of the uniform translation at the old attachment. The two original heights and the displacements of the additional vertices have the same bounds as before. Hölder over the fixed number of ends gives the asserted conditional estimate.

## Cancellation for each occurrence

We use only the part of the [time-face proof](ADJOINT_TIME_FACE.md#L92) within a protected interval. Write $l$ for its level. Take the interval length a small fixed fraction of the larger of the transverse pin separation and an optional time separation, rounding by grid powers. Its endpoints can be aligned on the next grid within a fixed fraction of this length, with both pin locations well inside it, by the bound $\delta_0 D$. The interval contains the whole modified portion whenever $r-l>C_n$. Inside it the two samples are separated by a fixed fraction of its length. The two normal arms of each change are a fixed distance from its end faces in the units of this length. We detail the estimate for a time gap comparable to or smaller than the transverse range below.

For each sample telescope its original minus cut reading into two terms, one difference at one pin with either the original or the cut at the other pin. This is an exact algebraic expansion of the product of the two replacements in (3) of the time-face proof. At each pin keep its placement variables integrated with their weights. At a differenced pin use the integrand
$$
          \frac{\lambda(\omega) W_{\rm old}
                            - W_{\rm new}(\omega)}{\bar\lambda},
            \qquad \bar\lambda=\int\lambda(\omega)\,d\nu(\omega).
                                                                    \tag{3}
$$
Here both pieces include their own early divisions on the altered portion. The remaining original factors are kept in common. The scalar $\lambda(\omega)$ is the later derivative for that placement alone, before the sum in (2) of the time-face proof. For fixed $n$ we have $|\bar\lambda|\ge c_n/X$ and $|\lambda(\omega)|\le C_n/X$ by the deterministic zero of both cap vectors. The identity (3) ensures the correct subtraction **before reflection**. The placement sum has bounded variation independent of $r$. At a pin with just a replacement take $W_{\rm new}(\omega)/\bar\lambda$.

Reflect by trace Hölder and shorten the protected interval array as in the time-face proof. The same difference of kernels occurs at every repeated copy of that interval, before expanding. After shortening the number of copies is a fixed integer $J$ independent of $l,r,K$. We now work with that finite array. It contains $k$ differences and possibly undifferenced replacements, with $k$ equal to $J$ times the number of original differences in that interval. All their marked regions are separated by at least $c a_l$ in space-time. The assignments, end maps, original factors and the changed-period comparison are the ones of the protected-interval calculation.

### Stopping before the copies can interact

Fix a large constant $C_0$ and put $h_r=\lceil C_0\log_M(2+r)\rceil$. For now suppose $r-l\ge2h_r$ and cut the calculation at $j=l+h_r$. All actual intervals of the copies are at distance at least $c M^{h_r}$ in grid $j$ units. On the joining grid use the formal sum with one independent parameter per placement in the shortened array, as in [the complete-string rule](ADJOINT_OPENING.md#L60). Keep the original selection and its numerical divisions. Through the common comparison stop $l+c'$ each numerical factor depends on at most one of these parameters. The parameter disks can be fixed since the size of the shortened array is fixed.

At $j$ the coefficient lists have the following properties in the slightly reduced exponents.

* An individual derivative is bounded in total norm by $C_n q_2^{r-j}$. At $a_r$ it is rooted on a fixed number of slots in the distinguished change. This gives a total norm $C_n$ by the connected expansion, since all extra positions are attached to this region. A change of singleton filling, if put on the deterministic branch, is also summed over the changed locations only. The [total-norm estimate for one variation](AVERAGED_WILSON_PATHS.md#L160) uses the per-record $O(M^{-2})$ gain and fixed lower-shift weights. It applies to this linearisation at the old trajectory, with the same choice $q_2=M^{-3/2}$. The bound holds at all intervening levels, including for the change of a numerical factor. Hence the log derivative of an individual scalar, summed over the rest of the original history from $j$, costs at most $C_n q_2^{r-j}$. There are at most three affected factors per step.
* A mixed coefficient in distinct parameters is bounded by $C_n(1+r)^C e^{-c M^{h_r}}$ at $j$. By restriction to selected whole bins, any nonzero record of that coefficient must hit slots descended from **each** of its marked intervals. This statement is for the logarithm with the original connected terms, with the endpoint and failure conventions retained. Missing a full modification on a selection removes its parameter even before coefficient extraction. The coefficientwise conventions for the inversions and the two changes on the failure sets preserve this restriction. Its determining support must therefore cross the stated distance. Use Cauchy on the fixed larger parameter disks and spend a spare support exponent. There are at most $C_n M^{C h_r}$ sites of the shortened array on this grid, so even the sum over all sites costs only a polynomial in $r$.

The same period estimate on the finer levels controls the difference of the initial scalar derivatives between the repeated and original copies. Their restrictions agree through grid $j$ up to a polynomial times $e^{-c M^{h_r}}$, since the preimages are unchanged there. The terms from all coarser levels in either comparison cost at most $C_n q_2^{r-j}$ by the first bound. Changes of the early numerical tensors and the altered early divisions between the periods have the smaller error $C_n\exp(-c M^{r-l-c'})$ by [the ordered product calculation](ADJOINT_TIME_FACE.md#L92). The original scalar factors on the unmodified portions are common to the two signs in (3). A product of these common factors is handled by the usual join estimate when the Hölder bounds are reassembled. In shifting or reflecting an interval it is important that its whole modification be kept a fixed fraction of $a_l$ away from the reflecting faces.

From grid $j$ through the fixed comparison stop there are $O(h_r)$ steps. Apply the chain rule to the normalised maps with the fixed number of parameters of the shortened array. All derivatives of those fixed orders are bounded by constants per step on the enlarged balls, by Cauchy with the numerical divisions on their physical branches. The maps can be differentiated at the actual base because the coefficient extension is defined there independently of the physical identities. On the terminal quotient use the absolute exponential bound and the fixed site count to obtain a polynomial in $1+l$ for the required derivatives, using the lower mass. The total chain rule cost through $O(h_r)$ levels is polynomial in $1+r$. For instance induct on the subset of parameters. At one step the terms are indexed by set partitions. For a fixed order $d$ the coefficient of its top derivative costs a fixed constant, and the products of lower derivatives cost at most the product of their exponential-in-step-count bounds. Enlarging the base constant depending on $d$ sums this recurrence. Therefore, for any subset $T$ of distinct variables the corresponding derivative of the final **divided** expectation is bounded by
$$
       C_n (1+r)^{C_n}
          \left(q_2^{(r-j)|T|}+e^{-c M^{h_r}}\right).            \tag{4}
$$
In fact at the input to the last steps, either a block of the chain rule uses at least two variables, paying the exponential distance, or all the inputs are separate first variations. This is why taking a single Cauchy estimate for the whole mixed derivative at the joining grid would be insufficient.

Expand the product of the differences in the shortened array. For a variable in a differenced position the operation on the raw expectation is $\lambda_{\rm old}-\partial_\tau$ at zero, before dividing by $\bar\lambda$. After factoring out the numerical divisions each such variable either differentiates the divided expectation or supplies a difference of scalar log derivatives. The latter is bounded by $C_n q_2^{r-j}$ plus the period error above. This expansion is exact since the scalar factors separate in the different variables. A plain replacement at an undifferenced position has no smallness requirement. Its inverse coefficient costs at most $C_n X$. Consequently (4) supplies $k$ factors of $q_2^{r-j}$ up to a polynomial, plus a polynomial times the distance error. The latter can be absorbed even for $k$ copies by taking $C_0>2$. Take the $J$-th root. That leaves one factor per difference in the original interval. As $q_2^{-h_r}$ is polynomial in $1+r$, it can be included in the polynomial.

Both samples have one difference, possibly at different pins. With the other through pieces and turns estimated by the ordinary upper bounds this gives, in the reflected root of the two-sample product,
$$
                 C_n (1+r)^{C_n} q_2^{2(r-l)}
                                G(f,g).                            \tag{5}
$$
We can use the same $l$ at both pins up to fixed additive constants. Here $G$ incorporates the costs of the through and turn sums and the preliminary refinements at the pins. It is a nonnegative function with uniformly bounded moments of every fixed order, by (3) and (13) of [the path note](AVERAGED_WILSON_PATHS.md) and the endpoint calculation above. The refinements cost at most $C(1+|\log D|)^{1-\sigma}$ in the exponent. At equal times $a_l$ is comparable to $D$ up to fixed factors. We use (5) for the product of the **differences**, before integration of the two path parameters. Cauchy or a triangle inequality separating the two signs before the repeated product would destroy the estimate.

## Integration and the two time rows

At equal times take the union of products of bins whose centre distance is at most $C a_{r-2h_r}$ as the near part. Its probability is at most $C a_{r-2h_r}^2$. The reflected one-bin bound and Cauchy between means bound this contribution to the squared comparison by $a_r^2\exp(o(r))$. Else apply (5). For each $p>1$ and $1/p+1/p'=1$, Hölder on the annuli of transverse distances gives an upper bound for the remaining integral of
$$
      C_{n,p} (1+r)^{C_n}\sum_{l\le r-2h_r+C}
                         M^{-3(r-l)} a_l^{\,2/p'}
                       \le C_{n,p}' (1+r)^{C_n} a_r^{\,2/p'}.
                                                                    \tag{6}
$$
There are only boundedly many changes in the chosen level for each annulus. The estimate uses the bounded density of the two-component displacement. With $p$ arbitrarily large and the two-gap bound of [the sphere cut](WILSON_SPHERE_CUT.md#L79), (6) proves (1). Time covariance within the remaining margins gives (2) by choosing the smallest $d_r$ larger than $2|t|$, up to a fixed mesh factor.

### A uniform estimate between positive heats

There is a gain for the negative energy norm. Assume the nonzero small-square test used in [the vacuum comparison](WILSON_VACUUM_TIME_ZERO.md#L16), choose the working cube sufficiently large, and take the fixed range of the graphs sufficiently small. Then
$$
                 \|(1+H)^{-1/2}(v-v_r)\|
                               \le C_\epsilon a_r^{3/2-\epsilon}.
                                                                    \tag{7}
$$
We give the uniformity in the relative time, since without it the fixed positive-time estimate by itself would not imply (7).

Take compatible small times $t=a_h$, $h\le r-2h_r-C$, and place the two copies at $t_0-t,t_0+t$ in the same full working cube. The reference time $t_0$ is aligned with the fixed stop. For the scalar cost of a whole unmodified path compare its old division to the division on the translated grid. Choose once and for all a fixed aligned positive time gap and a cube on which the original straight square paired with its conjugate at that gap has a strictly positive lower bound in the auxiliary division. This follows by the [comparison of the two normalisations](WILSON_VACUUM_TIME_ZERO.md#L16). The same pair for every graph and every sufficiently small common time translation, divided now by the factors for its actual positions, is bounded above and below by fixed positive constants. Indeed choose a fixed finite restart depth giving error less than a quarter of the reference lower bound by the two-input contraction. Then make the graph range and the common translation small enough that the positions round to the reference at that restart and on its coarser grids. This argument uses the reference square at sites of the stop. The second member of the pair is translated by a whole number of stop intervals. The same conclusion holds on the unshifted graph. Their bare numerators agree by the time translation of the whole pair. Thus the corresponding **whole** divisor ratio is bounded in both directions. One must make this comparison before distributing individual divisions over the pieces.

A separate estimate is needed for the derivative in (3). Keep one graph and its conjugate separated by that same fixed time gap. Insert the prescribed one-pin variation only on the first graph. Through $a_r$ the time shift by $a_h$ is by whole mesh units and all earlier divisions and end matrices are translated copies. The ratio of the actual differentiated numerator to the unmodified one, with their corresponding early divisions included, is therefore unchanged. By the numerical product identity the ratio equals the later single derivative plus an error $O_n(q_2^{r-C})$ in either position. To see this, compare at a fixed stop fine enough for the positive gap, using the single-variation estimate in total norm up to it. The last fixed number of scalar factors, if needed, have log derivatives of the same order. The normalised denominator is bounded below by the preceding paragraph. Consequently the two individual scalar derivatives differ by $O_n(q_2^{r-C})$. This argument also applies before averaging the placements. It avoids a loss depending on $h$ from the unaligned coarser grids.

Now apply (5) using the full transverse displacement including the time separation. All protected intervals can be chosen with $a_l$ comparable to $\max(D,t)$, up to fixed constants. On ordinary through pieces and at turns the same extra component only shortens the refinement. Use the triangle inequality before integrating the reflected root, and (3) of the vacuum comparison for the two-time product. Group the annuli as in (6), now only through $l\le h+C$. The innermost disk $D\le C t$ has probability at most $C't^2$ and uses the same last bound. This gives
$$
            \|T(t)(v-v_r)\|^2\leq
                    C_{n,p}(1+r)^{C_n}a_r^3\,t^{2/p'-3}.        \tag{8}
$$
The fixed-gap approximation by native graphs is performed at each $r,t$ as in the sphere cut. The constants in (8) are from the actual microscopic pairs after that approximation has been removed. Monotonicity of heat norms fills in between adjacent compatible times, and beyond a fixed positive time use the bound there.

Finally,
$$
      \|(1+H)^{-1/2}(v-v_r)\|^2
                      =2\int_0^\infty e^{-2t}
                                   \|T(t)(v-v_r)\|^2\,dt .
$$
Below $t=C a_{r-2h_r}$ use (1). This range has length $a_r$ times a polynomial in $1+r$. Above it integrate (8). The result is bounded by $C_{n,p}(1+r)^{C_n'}a_r^{\,1+2/p'}$ plus the contribution from (1). Take $p$ sufficiently large and the loss in (1) sufficiently small. This proves (7).

### Which derivative is still missing

Estimate (7) concerns the **undifferentiated** vector. In (2), smoothing with a test of duration proportional to $d_r$ and differentiating once can cost $d_r^{-1}$. In particular (1) alone then gives $O_\epsilon(d_r^{-\epsilon})$, which need not even tend to zero. Estimate (7) does not put the derivative of the vector in the same negative norm. The estimates concern a family of crossing readings and are not by themselves a density statement for a real energy space.
