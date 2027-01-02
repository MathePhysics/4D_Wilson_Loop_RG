# Ordinary output fields for signed analytic products through power eight

Consider the time-plane geometry of [the patch-space calculation](OPE_RG_PATCH_SPACES.md#1-the-two-approximation-problems) with mesh $s_j=L^{-j}$. Here we prove a **vanishing ordinary single-field error** for a quantitative class of actual retained observables. The result includes the endpoint at which two nonconstant factors first have enough size to contribute. We use the proposed [displacement estimate](OPE_RG_DISPLACEMENT.md), [quadratic propagation](OPE_RG_QUADRATIC_FLOW.md) and [straight strength calculation](OPE_RG_STRAIGHT_STRENGTH.md) at this endpoint. We separate below the part below the endpoint which does not require those improvements.

## 1. Result

Fix the number of patches $m$, a radius $r$ in grid units, a native centre $x=ae_0$ in the positive half and two constants $0<c_1<c_2$. Use a common compatible index $b=3\log_L j+O(1)$. For each alternative take at most $m$ time-ordered positions on the axis with first position $x$ and gaps in $[c_1/j,c_2/j]$ on the $b$ grid. A single factor $F_{\lambda i}$ is an invariant polynomial of the retained links in a radius-$r$ patch there. Write $\|\cdot\|_{\rm an}$ for the supremum over a common complex tube containing the weak input charts, including the real group. Use finite sums
$$
 X_{j,K}=\sum_\lambda c_\lambda\prod_i F_{\lambda i}(V_j)\;,\qquad
     \sum_\lambda |c_\lambda|\prod_i\|F_{\lambda i}\|_{\rm an}
                                 \leq L^{pj}\; .
 \tag{1}
$$
We allow $0\leq p\leq8$. The cost in (1) is before summing the alternatives. This result requires the analytic product bound. A bound on the mean absolute size of the final signed sum alone does not imply (1).

Let $\widehat X_{j,K}$ be the pullback to the original microscopic links. Take any $c_*> \max(0,p-4)\log L$ and put $d(j)=\lceil c_* j/\log j\rceil$ for $j\geq2$. For every fixed $N>0$,
$$
 \boxed{\displaystyle
 \limsup_{T\to\infty}\limsup_{K\to\infty}
  \sup_{X_{j,K}\ {\rm in}\ (1)}
     \operatorname{dist}_{*,K,T}
       \big([\widehat X_{j,K}],\mathcal V_{d(j),K,T}(x)\big)
                          \leq C_N j^{-N}\; .}
 \tag{2}
$$
For $p<8$ the right hand side can be replaced by $C e^{-c j}$ for some $c>0$. We take the physical limits at **each fixed $j$** before increasing $j$. In particular (2) does not require perturbing an interacting jet map through order $j/\log j$ at grid $j$. The growing number of ordinary derivatives comes only from a translation estimate on fixed labels.

For $p<8$ the [signed mean argument](OPE_RG_SIGNED_MEAN.md#3-the-ordinary-output-error-below-power-eight) now allows a bound only on the true mean absolute value of the whole sum. It does not require that the alternative functions be analytic. For any fixed $p$ with a fixed number of distinct placements see [the separate relative estimate](OPE_RG_MERGING_ALTERNATIVES.md#5-application-to-the-actual-retained-sums).

## 2. The first nonconstant coefficient of a bounded probe

Normalise each factor to chart bound one. At the retained index start the prepared weight-four propagation at its own centre. Its initial scalar, quadratic and remaining norms have a common bound depending on $r$. Let $b$ be the last index used in that centred calculation. The centre is retained down to $b$ and the positions are separated by order $j^2$ in its units. From [the prepared product estimate (4)](OPE_RG_QUADRATIC_FLOW.md#3-products-on-successive-grids) and [the reciprocal sum (4)](OPE_RG_STRAIGHT_STRENGTH.md#3-a-summable-reciprocal-error) the nonconstant isolated cover norm there is bounded by
$$
               C_r M^{-4(j-b)/m_0}(j/b)^{C_M}
                                 \leq C_r j^{C} L^{-4j}\; .
 \tag{3}
$$
Here $M=L^{m_0}$. The scalar output can be kept separately. It is bounded since the initial constant is bounded and the increments in the second line of the prepared estimate are summable against the geometric decay. For example increase the minimum strength so $M^{-4}\exp(C_M/X_i)<1/2$ throughout the controlled segment. This constant component passes as that constant through the remaining steps.

We detail why (3) bounds the difference from a constant in **physical** reflection norm. One must control the finite-period and joint logarithmic terms as well. At $b$ subtract the computed constant, common to all periods. On the fixed physical reflected array of [the uniform-period argument](OPE_RG_UNIFORM_PATCHES.md#3-the-pressure-cost-and-final-integral) the prior individual histories have bounded units with a fixed geometric allowance towards finer grids. The distinct copies have fixed positive physical spacing, so by [P, lines 797–813](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L797) the discrepancies and rows meeting multiple copies at $b$ cost at most $C e^{-c L^b}$ in these units. Constants factor out of the marked logarithm and make no new such row. In the smaller units $j^C L^{-4j}$ per copy the loss in this estimate is at most $e^{C'j}$ since the array size is fixed. As $L^b\asymp j^3$ the estimate still holds with a reduced exponent. Now continue crudely to a fixed end with bounded multiplicity as in [the replacement argument](OPE_RG_RETAINED_ACCURACY.md#4-simultaneous-differences-on-the-actual-quotient). The additional loss $L^{C'' b}$ is polynomial in $j$. The scalar denominator is controlled on the fixed quotient and the cell root passes the result to the required periods. It follows that for an individual factor there is a bounded scalar $\gamma_F$ with
$$
          \|[\widehat F]-\gamma_F\Omega\|_*
                                       \leq C_r j^{C} L^{-4j}
 \tag{4}
$$
in the stated cutoff upper limits. This is a single-slot estimate. A product bound cannot be deduced by multiplying these reflection norms.

For the product use the independent microscopic fits at $b$ of [the proof of (3) in the patch-space note](OPE_RG_PATCH_SPACES.md#2-lower-bounds-from-the-actual-marked-iteration). Choose the fixed fitting weight $D$ so large that the individual error and the whole product error are $O(L^{-(p+5)j})$ before the sum of coefficients in (1), taking $D>p+m+7$. The high fit $R_D(F)$ for each individual factor has norm difference from $\gamma_F\Omega$ bounded by (4) with a changed constant. The one-position Gram lower bound through that fixed $D$, uniform near $x$, therefore bounds **every nonconstant coefficient** of $R_D(F)$ by $C j^C L^{-4j}$. Its identity coefficient is bounded by $C$. This comparison is between physical vectors on the same microscopic basis, so the two control histories need not coincide.

For $p<8$ use instead the estimate (10) of [the consecutive fits](OPE_RG_PROBE_RATE.md#6-keeping-the-individual-output-weights) to bound every nonconstant coefficient by $C_\varepsilon L^{-(4-\varepsilon)j}$. Choose $\varepsilon$ small compared with both $8-p$ and the strict slack in $c_*$. That argument uses the fixed-order spectral margin of P. It avoids using the stronger parity and strength estimates in (3)–(4).

## 3. A fixed-order bound at the logarithmic positions

We give a direct way to obtain the fixed-order estimate needed below. For any fixed finite list of ordinary labels at the allowed positions and any $A>0$, there is a fixed weight $D_A$ for which the distance of that list to the single span through $D_A$ at $x$ is $O(j^{-A})$ in the physical limits. The assertion includes lists obtained by omitting positions. It needs no signed coefficient estimate.

To see it, use a second auxiliary retained index $k$ equal to $H b$ rounded upwards to a common grid, for a sufficiently large **constant** $H$. Apply the replacement estimate [(6)](OPE_RG_RETAINED_ACCURACY.md#4-simultaneous-differences-on-the-actual-quotient) from $k$ down to $b$. That displayed bound precedes its simplification using $b=o(k)$. Explicitly, for a chosen fitting dimension $D'$ and fixed slot exponents $p_i>d_i+1/8$, the cost is at most
$$
         C L^{-(D'+1/4-\sum_i p_i) k+C_{D'} b}\; .
$$
First take $D'>\sum_i p_i+1$ and only then choose the fixed $H$ large enough to make this $O(j^{-A-1})$, using $b=3\log_L j+O(1)$. In this range the separation at $b$ is still at least $c j^2$ and the inherited discrepancy at $k$ pays $\exp(-c M^{(k-b)/m_0})$. The dependent stencils of the retained choices have diameter $O(s_k(1+\log(2+k))^2)$, negligible beside $1/j$. These are the other two places where the size of the gap between the grid indices is used. The array comparison is unchanged.

The resulting product on the $k$ grid has a fixed number of links, a fixed power bound on its mean size and diameter $O(1/j)$. For example $1/j\leq C s_k^{1/(4H)}$. Now apply [the separated-patch estimate](OPE_RG_SEPARATED_PATCHES.md#1-estimate) on that grid at a sufficiently large **fixed** accuracy power. It gives the desired $O(j^{-A})$ approximation through some finite $D_A$. Both uses have the [uniform-period bounds](OPE_RG_UNIFORM_PATCHES.md). The auxiliary $k$ here is used only to estimate fixed ordinary products. It does not replace the original grid $j$ in (1).

## 4. The sum and the cutoff in ordinary weight

After fitting and expanding in the fixed ordinary basis, sort the terms by the number $k$ of nonconstant slots. The total coefficient cost in each class, including the sum over alternatives, is bounded for $k\geq1$ by
$$
                  C j^C L^{(p-4k)j}\; .
 \tag{5}
$$
This uses (4) and the **joint** product error in Section 2. The power of $j$ can be fixed uniformly since there are only finitely many labels and at most $m$ slots in each alternative. The identity component is an allowed output and costs no error.

For $k=1$ the label may be displaced by $C/j$ from $x$. At a fixed label of weight $d\leq D$ the Hilbert Taylor expansion about $x$ is bounded in a complex ball of fixed radius by [the translated-field argument](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail). The physical derivatives of order $l$ have weight at most $d+l$. The error through weight $d(j)$ is therefore bounded by $C(C'/j)^{d(j)-d+1}$ for large $j$. By (5) its total cost is bounded by
$$
       \exp\big(((p-4)\log L-c_*)j+o(j)\big)\; .
$$
It decays exponentially by the strict choice of $c_*$. For $k\geq2$ the norm of a fixed unexpanded product is at most polynomial in $j$ by the reflected estimate of [P, lines 2152–2161](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2152), since the minimum spacing is at least $c_1/j$ with fixed exterior margins. Thus for $k\geq3$ the whole term can be omitted with exponentially small error. For $p<8$ the bound with $4-\varepsilon$ in place of four gives the same conclusion for $k=2$, as well as the required single-slot estimate.

At $p=8$ the cost in (5) for $k=2$ is polynomial in $j$. Apply Section 3 to the finitely many pairs of labels with $A>N+C+1$, where $C$ is the power in (5). The resulting weight is fixed once $N$ is fixed, so it is below $d(j)$ for large $j$. This proves (2). At each fixed $j$ all the fitted ordinary positions and labels form a finite collection. Bounds for their limiting vector errors can be used uniformly over the coefficient balls at that $j$ by entrywise Gram convergence. No uniform cutoff bound for the newly used derivatives of order $d(j)$ is needed. $\square$

## 5. Consequences and scope

If a fixed physical vector is approximated in the successive reflection norms by trials (1) with $p\leq8$, it lies in the closed ordinary single-field space. In fact the distance of the target to the span through $d(j)$ is bounded by the original trial error plus (2). This applies to targets tested against arbitrary opposite polynomial or admissible Wilson lists by Cauchy–Schwarz.

For the analytic probe rate of [the two-probe calculation](OPE_RG_PROBE_RATE.md#1-the-quantity-measured-at-the-retained-mesh), with $j=\eta n+O(1)$, the same proof with coefficient budget one yields, for each fixed radius and every fixed $N$,
$$
                         E_{n,r}(\eta)\leq C_{N,r,\eta} L^{-8j}j^{-N}\; .
 \tag{6}
$$
Indeed the one-slot terms have zero distance to the **closed** single span, the two-slot cost is $L^{-8j}$ times a polynomial and the fixed-order estimate can be used to every inverse power. Choose the initial product fit accuracy above eight. This is stronger than the upper rate at weight eight, but it does not strictly lower its exponential rate.

The endpoint in (2) is included. No assertion is made that it is optimal. For two nonconstant labels the [signed construction at gaps of order $1/j$](OPE_RG_LOG_DISTANCE.md#1-a-retained-approximation-with-a-fixed-power-cost) has the available cost exponent $p_A+p_B+\kappa\lambda/\log L$, where $p_A,p_B$ may be taken arbitrarily close to $d_A,d_B$ from above. Already for two weight-four labels a nonzero compact filter has $\kappa>0$. The resulting **upper bound** is strictly above eight at each fixed $\lambda>0$. One cannot set $\lambda=0$ in that construction. Nor does the scalar lower bound for the coefficient sum measure the best possible cost of an interacting trial. The estimate for arbitrary finite products with no restriction on their cost remains open.
