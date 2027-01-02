# Joint densities of retained patch observables

We replace the chart norm restriction in the [analytic two-probe rate](OPE_RG_PROBE_RATE.md) by the mean absolute value in the true law. The main additional issue is that a function on several patches can be concentrated on a rare event for their joint distribution. We first compare the joint distribution with the product of its marginals, uniformly over events. We do not assume cluster decay in physical distance.

## 1. Setting and claims

Use the common retained mesh $s_j=L^{-j}$ in P after the switch and fix $m$ patches, each in a radius-$r$ box in grid units. The centres are on a common compatible grid $b=3\log_L j+O(1)$, in an $o(1)$ neighbourhood of $ae_0$ for fixed native $a>0$. The minimum separation is at least $c/j$ with $c>0$ fixed. The patches and their backward neighbourhoods are then disjoint. The case of the successive time gaps in [the power-eight note](OPE_RG_POWER_EIGHT.md#1-result) is included. The period is on the chosen sequence and the physical mirror margins are fixed and positive.

Write $\mu$ for the joint law of the patches at grid $j$ and $\mu_i$ for their marginals. The following statements are uniform over the prescribed positions in the order of limits $K\to\infty$, $T\to\infty$, then $j\to\infty$. More explicitly we obtain, for every $\zeta>0$ and large $j$,
$$
 \boxed{\displaystyle
     \limsup_{T\to\infty}\limsup_{K\to\infty}
       \sup_{\rm placements}
       \left\|\frac{d\mu}{d(\bigotimes_{i=1}^m\mu_i)}-1\right\|_\infty
                            \leq C_\zeta L^{-(8-\zeta)j}\; .}
 \tag{1}
$$
The constants can depend on $m,r,c,a$. More generally fix any $h\geq1$ and allow minimum distance $c j^{-h}$, with centres on the compatible grid $b=(h+2)\log_L j+O(1)$. This variant is proved in Section 6. We can take $0<\zeta<1$. This is a relative estimate under the unmarked law. The power eight is twice the first nonconstant field weight. There is **no assertion of independence** at finite cutoff. We will also obtain the relative estimate in the presence of centred insertions in Section 3.

We use the [short-distance reading estimate](OPE_RG_SHORT_READING.md). In the sequel an inequality in physical upper limits permits an arbitrarily small enlargement of its constant when used at fixed $j$ and sufficiently large $T$, then sufficiently late $K$. The suprema over permitted observables at those parameters are taken before the upper limits. This convention avoids interchanging a supremum with pointwise convergence of a growing family of Gram entries.

## 2. Simultaneous replacement of normalised factors

Let $F_i$ be gauge invariant and measurable on patch $i$, with $\int |F_i|\,d\mu_i\leq1$. For a product of such factors we claim replacement by the individual fits of [the single-patch argument](OPE_RG_SHORT_READING.md#2-one-fit-and-two-distances) with error $O(L^{-Pj})$ at any prescribed fixed $P>0$, both in expectation and in reflection norm of the pullbacks.

First condition on the preceding field and seeds in the last chord step producing the retained field. Call this conditioning $\mathcal G$. The patch functions are conditionally independent under this conditioning. The conditional and unconditional marginal densities relative to Haar are between $e^{-C_r(1+j)}$ and $e^{C_r(1+j)}$ by [the local chord bound](OPE_RG_FIXED_PATCH.md#2-eliminating-arbitrary-dependence-on-the-local-links). Thus for a fixed $B_0$ one has
$$
        \mathbb E(|F_i|\mid\mathcal G)\leq C L^{B_0 j}\; .
$$
Choose the Haar projections $F_i^\circ$ at accuracy $A_0>P+mB_0+2$, so
$$
   |\mathbb E(F_i-F_i^\circ\mid\mathcal G)|\leq C L^{-A_0 j}\; .
$$
The bound on the conditional mean of $F_i^\circ$ follows by addition. Telescope the **product of conditional means**, with all means taken at the same conditioning data. This bounds the difference of the two pulled-back products in supremum norm by $C L^{-(P+1)j}$. We have used neither a small absolute conditional error on $|F_i-F_i^\circ|$ nor independence in the marginal law. In particular this step is valid even for highly concentrated $F_i$.

The projected factors have individual rooted bounds $U_i\leq C L^{B j}$ for $B=B(r,A_0)$. Choose a common fitting weight $D$ large enough for the short estimate at the desired $\delta$, and for accuracy $P+1$ in the following comparison. Match all the factors at grid $b$ to the microscopic sections through $D$ separately. The placement of all alternative coefficients is fixed on the cover. For the product, use the difference telescope [of the retained replacement](OPE_RG_RETAINED_ACCURACY.md#4-simultaneous-differences-on-the-actual-quotient) in the direction with microscopic fitting columns. Each term contains a difference. At $b$ the difference has unit $C_D U_i L^{-(D+1/4)(j-b)}$ by the backward sum. An unchanged input can use $C_D U_i L^{j-b}$ by the crude forward bound in [the product fit](OPE_RG_PATCH_SPACES.md#2-lower-bounds-from-the-actual-marked-iteration). At the introduction of the retained factors the individual prehistories are covered by the enlarged geometric allowances. The distance factor there is at most $\exp(-c'L^j/j)$ in the early errors. All control stencils at this fixed weight are separated through $b$, since the minimum distance at that grid is at least a constant times $j^2$. The remaining raw integrations from $b$ to a fixed terminal end cost $L^{O_D(b)}$. Thus the product error in the original norm is at most
$$
                     C_D L^{mB j+(m-1)(j-b)-(D+1/4)(j-b)+C_D' b}\; .
 \tag{2}
$$
Choose $D>mB+m+P+3$. The fixed array comparison in [the uniform-period argument](OPE_RG_UNIFORM_PATCHES.md#3-the-pressure-cost-and-final-integral) absorbs the dependence on the working period. All numerical coefficients of the polynomials obtained by Haar projection on that period are kept fixed in the array. The mean error follows by testing against the identity. These choices establish the simultaneous assertion in Section 1 of the short-distance note. In increasing $D$ one uses a common fixed $B$ from the **initial** analytic bound, with the fixed norm equivalences subsequently charged to $C_D$.

## 3. Centring and the moment bound

For the following estimate take $k$ of the factors, all with mean zero and mean absolute size at most one. For any $\varepsilon>0$ the result in the physical upper limits is
$$
       \left\| \left[\widehat{\prod_{i=1}^k F_i}\right]\right\|_*
                       \leq C_\varepsilon L^{-(4k-\varepsilon)j}\; .
 \tag{3}
$$
Indeed first choose $\delta$ and the loss in [the single coefficient estimate (1)](OPE_RG_SHORT_READING.md#1-result) sufficiently small for the fixed $k$, and take $P>4k+2$ in Section 2. All nonconstant coefficients in a single fit are at most $C L^{-(4-\varepsilon/(2k))j}$ after reducing those losses. The constant coefficient has the same bound. To see this, take the true expectation of the single fit. Its error against the centred factor is at most $C L^{-Pj}$. The means of the finitely many other fields are bounded, so solving for the coefficient of the identity proves the claim. The constant here is not assumed to be a vacuum subtraction in the working volume.

Expand the product of these fits in the fixed ordinary basis. Each surviving term has the full $k$ coefficient factors, even if some basis slots are the identity. Its vector norm is bounded by a polynomial in $j$ by [P, lines 2152–2161](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2152), applied to the reflected list at minimum separation $c/j$. At each fixed $j$ the Gram limits used here concern a finite set of positions and labels. The finite coefficient bounds give uniformity over all fits. Absorb the polynomial in the spare exponential and include (2). This proves (3), hence also the same bound on the absolute expectation.

For general normalised $F_i$ subtract the mean in each slot and expand. The empty subset gives the product of means. Every singleton has expectation zero. A term with $k\geq2$ centred factors has at most $2^k$ times the bound (3). Consequently
$$
       \left|\mathbb E\prod_{i=1}^m F_i-\prod_{i=1}^m\mathbb E F_i\right|
                            \leq C_\zeta L^{-(8-\zeta)j}\; .
 \tag{4}
$$
The same estimates for arbitrary real or complex factors follow by multiplying by the product of their actual marginal $L^1$ norms.

## 4. From rectangles to densities

The joint law and each marginal have continuous strictly positive densities relative to the products of Haar measures at fixed parameters. This follows by averaging the product of the last chord densities at fixed means. Dominated convergence at fixed parameters is sufficient. There is no uniform lower bound on the minimum of these densities asserted in this step.

The retained field law is invariant under the site gauge group. In the stated geometry no two patches share a vertex. The gauge action on the union contains the independent actions on the different vertex sets. Thus the integral of a product of arbitrary patch functions equals that of the product of their separate gauge averages. Their individual means are preserved and the marginal $L^1$ bounds do not increase. This extends (4) to all bounded rectangle tests. It is essential that the factors being averaged are on disjoint vertex sets.

For Borel events $D_i$ of positive marginal probabilities insert $\mathbf1_{D_i}/\mu_i(D_i)$ in (4). This gives the relative error bound (1) on their product rectangle. At fixed finite parameters shrink such rectangles to any specified tuple of link values. Positivity and continuity of the two densities show that the ratio of the two masses tends to the density ratio there. Alternatively apply finite product partitions and conditional expectation to the ratio. The bound in (4) was uniform in the normalised factors at these parameters. Hence the sup norm of the density error satisfies (1) with the same constant. $\square$

In particular for any nonempty proper split of the patches into two families, the conditional density of one given the other relative to its own marginal is $1+O_\zeta(L^{-(8-\zeta)j})$, uniformly up to null sets. This follows by dividing the full ratio by the two subset ratios, each bounded away from zero for large $j$. The same statement for an **exterior signed measure** would be stronger. That measure need not be positive and is addressed separately below.

## 5. Arbitrary functions of a union

Let $F$ be gauge invariant on the union, with $\mathbb E_\mu |F|\leq1$. By (1), at large $j$ and sufficiently large period and late cutoff,
$$
             \int |F|\,d\!\bigotimes_i\mu_i
                       \leq (1-C_\zeta L^{-(8-\zeta)j})^{-1}\; .
 \tag{5}
$$
Project conditionally on finite product partitions in this **product** measure. The corresponding simple functions are finite sums of rectangle functions. Their total cost, the sum of the products of the marginal $L^1$ norms including the absolute scalar multipliers, is bounded by the right hand side of (5). Indeed each partition atom contributes its probability times the modulus of its average. Use increasing finite Borel partitions that generate the patch spaces, so the simple functions converge in product $L^1$ and hence also in the true joint $L^1$. Gauge average separately on the patches. The target is preserved because of the independent site actions on the disjoint patches. The total cost bound is unchanged or decreased.

At fixed $j,K,T$ passage of these approximations to pulled-back vectors is continuous in the true joint $L^1$. For a difference $E$ on the union, use the uniform upper bound on the conditional chord density given the preceding field and seeds, and the positive lower bound on the marginal density at the same fixed parameters. This gives $\|\widehat E\|_\infty\leq C_{j,K,T}\|E\|_{L^1(\mu)}$. The constant need not be uniform since these approximations are taken first. Thus estimates summable in the product of the marginal $L^1$ sizes extend to the arbitrary joint input in (5), with no factor counting the number of atoms. In a finite-dimensional fit one may pass to the closure of its coefficient ball, or take the infimum of the physical errors directly.

This establishes the following useful replacement rule. A unit-mean-absolute joint trial at the stated positions can be approximated to any fixed power $L^{-Pj}$ by sums of products of ordinary labels through a fixed weight per site. For positive weights the coefficients in each product have the factors $L^{-((1-\delta)d_A-\varepsilon)j}$ of the short reading. Identity factors have bounded cost. The rule holds with the sum of the absolute weighted costs bounded uniformly. To use it choose $\delta,\varepsilon,P$ before the finite weight and all cutoff thresholds. The initially large factor from (2) of the short reading no longer multiplies the final physical coefficients.

## 6. Polynomially small gaps and the exact two-probe rate

For gaps at least $c j^{-h}$ in the variant of Section 1 simply use the finer comparison end $b=(h+2)\log_L j+O(1)$. A list originally on the coarser compatible grid is still aligned. In [the short calculation](OPE_RG_SHORT_READING.md) the smaller reflection margin is chosen at $q=(1-\delta)j+O(1)$ and $q-b$ still tends to infinity. The last distance in controlled grid units is at least a constant times $j^2$. The crude continuation to the fixed end costs $L^{C_D b}$, a polynomial in $j$. The unexpanded ordinary products cost a polynomial with exponent multiplied by at most $h$ by [P's nearest-neighbour bound](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2152). Each of these costs is absorbed by the same strict exponent margins. Thus (1) holds for the stated variant at each fixed number of positions. This does not give a density comparison for a number of patches increasing with $j$.

For a further consequence use the notation of [the rate theorem](OPE_RG_PROBE_RATE.md#1-the-quantity-measured-at-the-retained-mesh). Replace its two analytic probes by one arbitrary invariant function of the two patches of mean absolute size at most one. Denote the corresponding upper rate including the outer supremum over fixed radii by $B_1(\eta)$. Then for each fixed $\eta>0$,
$$
        \boxed{\displaystyle
         B_1(\eta)=B(\eta)=
            \sup_{A,B}L^{-\eta(d_A+d_B)}
                                      \exp(-S_{AB}^2/8)\; .}
 \tag{6}
$$
The bound in the other direction in Section 5 of the earlier rate note required $\eta\downarrow0$ at fixed radius. Here (6) uses both comparisons of the present calculation.

Indeed the lower bound follows from the inclusion of the normalised analytic products. For the upper bound fix $\delta,\varepsilon>0$ small and a desired error exponent $P$. Apply Section 5 with two patches and take the finite Gram limits on the fitted labels as in [the two-probe proof](OPE_RG_PROBE_RATE.md#3-upper-bound-from-the-two-independent-fits). The placements are finite at each $j$ and the finite product coefficients have bounded sums there. Pairs containing the identity disappear after the ordinary projection limit by the translated-field theorem. Using the restricted-grid rate (3) of that proof gives the upper bound
$$
 \max\left\{L^{-\eta P},\
   L^{2\eta\varepsilon}
     \sup_{A,B}L^{-\eta(1-\delta)(d_A+d_B)}
                                   e^{-S_{AB}^2/8}\right\}\; .
$$
Here the supremum was enlarged from the finite list only after taking the rate, and the displayed bound is independent of the fixed patch radius. For $\delta\leq1/2$ the tail at total weight greater than $w$ is at most $L^{-\eta w/2}$. Thus the supremum converges to $B(\eta)$ when $\delta\downarrow0$, even if the weight needed for the intermediate comparison grows. Take $P$ arbitrarily large and the two losses arbitrarily small to obtain (6). The formula is valid also when that rate is zero. It does not assert zero rate.

The [estimate on a sum of overlapping alternatives](OPE_RG_SIGNED_MEAN.md) uses the density comparison only on small subsets of a larger family of positions.

## 7. Sharpness of the exponent of the unsigned density ratio

The exponent eight in (1) cannot be replaced by a larger fixed exponent for all sufficiently large fixed patch radii. This concerns the actual **unprojected** two-patch law. The proof uses the first positive weight, and does not assume any missing OPE component.

Take the two centres at $a$ and $a+t$ on the time axis, with $c_1/j\leq t\leq c_2/j$ on the prescribed comparison grid, $0<c_1<c_2$. Choose a fixed nonconstant weight-four label $A$ of positive connected reflected norm, for example the action-density direction of P. Use the conjugate reflected label $A^\sharp$ at the earlier position. In the chosen infinite-volume state,
$$
 \begin{aligned}
 S_*(A^\sharp(a) A(a+t))-S_*(A^\sharp)S_*(A)
      &=\|[(A-S_*(A)1)((t/2)e_0)]\|^2\\
      &\geq c_A>0
 \end{aligned}
$$
for all sufficiently small $t>0$. The inequality follows from the positive connected Gram bound at one fixed separation in [P, lines 1992–1996](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1992) and heat contraction in going to that separation. No divergence estimate at $t=0$ is needed.

Choose [the retained representatives](OPE_RG_RETAINED_ACCURACY.md) of these labels with a fixed positive accuracy and uniformity over periods as in [the reflected array argument](OPE_RG_UNIFORM_PATCHES.md#3-the-pressure-cost-and-final-integral). Denote them by $U,V$. Their joint expectation and both individual means reproduce the original moments up to $o(1)$ in the successive physical limits. The means of the original labels are bounded, and the retained product has the joint expectation of the pullback. At each $j$ only a finite grid of times is in use, so this gives a lower bound $c_A/2$ on the absolute covariance, uniformly on that grid for large $j$ in those limits. Take the radius $r$ large enough to include the fixed stencils. For the same two representatives,
$$
                   \|U\|_\infty\|V\|_\infty
                          \leq C_\varepsilon L^{(8+\varepsilon)j}
$$
for every $\varepsilon>0$ by the last part of [the single-cost estimate](OPE_RG_SIGNED_MEAN.md#4-conversely-the-real-cost-of-a-fitted-ordinary-field). Neither the radius nor the choice of representatives has to vary with $\varepsilon$.

Write $w=d\mu/d(\mu_1\otimes\mu_2)$ and let $\pi=\mu_1\otimes\mu_2$. The covariance is the integral of $UV(w-1)$ against $\pi$. Thus for any fixed $1\leq h\leq\infty$ the two physical bounds are
$$
 \boxed{\displaystyle
 c_\varepsilon L^{-(8+\varepsilon)j}
       \ \leq\ \|w-1\|_{L^h(\pi)}
       \ \leq\ C_\varepsilon L^{-(8-\varepsilon)j}\; .}
 \tag{7}
$$
The left inequality holds in successive lower limits, uniformly in the permitted times. The right holds in the corresponding upper limits. Indeed the left follows first for $h=1$ and the right first for $h=\infty$. This proves the common logarithmic exponent. For a fixed larger number of patches with a pair of this type the lower bound persists by marginalising to that pair.

In particular, if $I(\mu)=\int w\log w\,d\pi$ denotes their mutual information in natural units, then
$$
             \lim_{j\to\infty}\limsup_{T\to\infty}\limsup_{K\to\infty}
             \left|\frac{\log I(\mu)}{j\log L}+16\right|=0\; .
 \tag{8}
$$
For large $j$ the density ratio is between $1/2$ and $3/2$ in the required limits. The function $u\log u-u+1$ has second derivative $1/u$ there, and $\int(w-1)\,d\pi=0$. This bounds $I$ above and below by fixed positive multiples of $\|w-1\|_2^2$. Now apply (7) and let $\varepsilon$ decrease to zero. The covariance which forced the lower bound is a vacuum contraction. It belongs to the ordinary OPE and by itself gives no lower bound on the projected error in (6).
