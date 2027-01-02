# Local reverse estimates with an exterior weight

Use [the noisy IV history and indices](YM4_Nested_IV_Defects.md), with all measures at the original microscopic period. Write $\mu$ for its unselected law. Let $a=a_i$ with $\eta K\le i\le K-C_0\log K$. Constants $C_0$ in the upper bound may always be increased by a fixed amount. A specified set of links or patches in this calculation is within $K^A a$ of $o$ for fixed $A$. All powers in the counts are fixed, including those used for auxiliary enlargements.

Let $E$ denote any group of microscopic links. Let $0\le w\le1$ be a measurable function of $E$, $p=\mathbb E w$, and put
$$
                   L_k(V_k,dz)=\mathcal L(E\mid V_k)(dz).
$$
Use total variation norm with supremum over tables of modulus at most one, and define
$$
       J_k(e)=\int\mu_k(dv)\int w(z)|\partial_e L_k(v,dz)|.
$$
The absolute value is variation of the signed derivative measure. We use invariant unit derivatives, or their fixed basis sum. No derivative on $E$ is needed. For any fixed $\tau>0$, at a specified link $e$ of $V_i$ separated from $E$ by $K^\tau a$,
$$
                 J_i(e)\le {\cal D}_i(w).                           \tag{1}
$$
Here and below the following bound can be used with constants adjusted, at all sufficiently late cutoffs:
$$
  {\cal D}_i(w)=
       e^{-c(\log K)^5}p+
       e^{C(\log K)^2}\mathbb E[w D_i(U)]+ e^{-c K^{3/2}}.          \tag{2}
$$
The local charge $D_i$ is as in (1)–(2) of [the nested estimate](YM4_Nested_IV_Defects.md), with the fixed powers enlarged. In applying that estimate one can use exponent $10$ there, as follows from its proof with the indicated choices ($40$ in the probability exponent). In (2) we can decrease the constant in the last exponent, or use a power strictly between $1$ and $3/2$. Finitely many polynomial counts and $\exp(C'\log^2 K)$ can be included on the left with changes in these constants.

For a set $A_0$ of microscopic links in the specified range at distance at least $K^\tau a$ from $E$, there exists a probability kernel $Q_i$ on $A_0$ using only links in its $K^\tau a/4$ enlargement on $V_i$ such that
$$
 \left\|w(z)\big\{\mathcal L(V_i,E,A_0)
      -\mu_i(dv)L_i(v,dz)Q_i(v,dA_0)\big\}\right\|_{\rm TV}
                         \le {\cal D}_i(w) .                         \tag{3}
$$
In particular one uses the same $Q_i$ for $w=1$ and for a selected exterior event. For the statement about invariant readings one may take the kernel invariant under changes of frames in the argument, with independent Haar restoration on the raw output. We explain this at the end.

## Comparing a one-step score with an integral on a chart

Use a step from $U'=V_{k^+}$ to $V=V_k$, $k=i+O(\log K)$. Write $s_e$ for the derivative of the log chord density at link $e$ of the output at fixed input and choices. Thus $|s_e|\le CK$ and $\bar s_e(V)=\partial_e\log p_k(V)=\mathbb E[s_e\mid V]$. These identities also give polynomial bounds on fixed-order derivatives of the marginal log in individual links. Use the [positive joint density (4) and coordinate forest](../../Working/YM4_Local_RG.md#a-comparison-of-conditional-probabilities). In particular all site gauges internal to the forest are independent Haar variables. In these coordinates (6) there defines a product of balls on the remaining input links relative to the local references determined by $V$.

Take $l=K^\epsilon$, with $0<\epsilon$ sufficiently small independently of $k$ and below $\tau/10$. On a cube of side comparable with $l$ about $e$ hold the data outside fixed, including $V$ everywhere. Restrict the free variables to (6) and require (6) in a fixed multiple enlargement. Require the true output there to have plaquette defects at most $(\log K)^B/\sqrt{X_k}$. Impose also absence of fixed-threshold plaquette defects of both grids in the larger $K^{40}$ enlargement, and the simultaneous sparse bound away from the cube with room as in [the reverse exchange](../../Working/YM4_Local_RG.md#exchange-of-the-two-interiors). The large enlargement can be increased when necessary. On the input these conditions beyond the varying patch need only be on the fixed variables: choose the ball radii small enough that all plaquettes meeting them are below the fixed thresholds on the entire product. Here and below violations other than global sparsity are included in the events of the nested estimate. Indeed small input plaquette defects in a sufficient enlargement and small chord displacements imply the reference ball requirements by the fixed forest paths, the regular step and the drift estimate. We use the narrower shrinking bounds only on actual configurations to imply the chart conditions. They are not restrictions on the integration in these balls.

On this restricted conditional law the mean of $s_e$ differs from $\bar s_e(V)$ by at most
$$
                              C e^{-c l}.                           \tag{4}
$$
We give the details of the comparison, since bounding an error just under the unweighted joint distribution here would lose the factor $p$ in (2).

First, take two held configurations with the same $V$ on the enlargement of the small cube, satisfying the conditions above. In a concentric region meeting both use the [shortened regular interactions](YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid). Explicitly the approximating log of the input on the full grid has the $K^{30}$ range for its mandatory part, which has no term meeting the region. The ordinary and chord terms that can feel changes of the interior can be shortened to a sufficiently small fixed fraction of $l$, with total log error $K^C e^{-c l}$. This uses the ordinary record tails, the fold for fixing auxiliary arguments and the weighted drift contraction. For chord outputs farther away, first shorten at $K^2$ as in that calculation, and only then count affected outputs. The replacement of $s_e$ itself by the corresponding local score has the same error by the formula for this one chord. On the product of balls the potential retained including Haar coordinates satisfies (7) of [the reverse calculation](../../Working/YM4_Local_RG.md#a-regular-separating-region) at all points. The proof by localisation there uses only fixed charts for the varying links, with (6) in the small box and buffer and the absence of mandatory labels in the much larger neighbourhood. One can keep the stronger requirement that the fixed nonvarying input links in the large neighbourhood outside the buffer have defects below a sufficiently small fixed threshold.

The marginal law in the inner third of the small cube has ratios within $\exp(\pm K^C e^{-c l})$ for the two choices of exterior, in the same coordinates. In fact hold these inner variables at arbitrary points of their balls and integrate the middle region. The four-corner log ratio is bounded by $K^C e^{-c l}$ by the weighted Neumann argument (8)–(9) of the reverse calculation with separation a fixed fraction of $l$, on the shortened terms. All factors depending only on the inner variables are the same. Normalising the ratio gives the claim. This comparison also applies across two different periods with matching local grid phase, provided the shorter period has side at least a sufficiently large multiple of $l$ in these units and both histories have the same cover parameters. On an entirely regular short period there is no mandatory term anywhere, and the finite ordinary corrections have exponentially small incidence. The common terms are read on the cover. If one needs only the interior law, the same argument applies on a union of polynomially many cells, with a distance-$l$ buffer around the specified part. A distance function to that part gives the exponential weight in (8). The number of variables in both boundaries is polynomial, and one uses the whole product of balls including the intervening coordinates.

To identify the mean in (4), complete $V$ on a compatible short torus with side of order $l$ and sufficiently large constant ratio, keeping its values around $e$. One can first apply a tree gauge on a cube so that every relevant link is within $C l^2(\log K)^B/\sqrt{X_k}$ of identity. Fill the rest by identity. The complete output is then uniformly in the weak domain. Alternatively fold the surrounding cube using common coordinates. Rotate the derivative at $e$ with the gauge. In the short volume the *unrestricted* posterior lies in all the indicated reference balls except with probability $\le e^{-c X_k}$. Indeed the prior on $U'$ charges any fixed-threshold violation by at most $\exp(-c'X_k+C l^4\log K)$ by the short-cube bound at the preceding step. If there is no such violation, failure of the reference comparison on a free link implies a fixed-size chord deviation by (6) of the reverse calculation, with its own pointwise exponential cost in the joint density at this fixed $V$. The normalising chord factors cost at most $\exp(C l^4\log K)$. For the denominator integrate $U'$ within $c/\sqrt{X_k}$ of identity at every link in the chosen frames. By the all-passing scalar formula the relative prior mass is at least $\exp(-C l^4\log K)$: the extensive constants cancel in the upper and lower integrals, and the weak action is quadratically bounded there. All deterministic centres are within $C/\sqrt{X_k}$ of identity on that set and the output chord cost is bounded by $C l^8(\log K)^{2B}$ in total. Choose $\epsilon$ so this and the volume cost are $o(X_k)$. This argument uses the actual densities of the two steps on that short period.

Finally the marginal score on the short output and $\bar s_e(V)$ on the actual period agree up to $C e^{-c l}$. The large-period formula (3) of the reverse calculation and the ordinary expression on the short period give this first for a log difference in link $e$: mandatory terms on the large grid are unchanged and the common cover terms of radius less than a fixed fraction of $l$ agree. The other ordinary terms have total oscillation $K^C e^{-c l}$. Use a difference of size $e^{-c' l}$ with $c'$ small and the polynomial second derivative bound from the last chord on both periods. Thus no derivative of a value error has been used. On the short grid the score is the actual conditional chord mean. Apply the preceding comparison of the interiors for $s_e$, with the short posterior on its passing set, to obtain (4). The small torus is used to calculate this score, and is never used for the unknown probability of an exterior event.

## The one-step estimate in first norm

On a product of the balls with the shortened potential the following first-norm inequality holds, including the internal site gauges in an enlarged patch:
$$
              \int |g-\bar g|\le C K^C\sum_f\int|\partial_f g| .   \tag{5}
$$
Here the derivatives on the right may be taken in the original input links in a fixed enlargement. For the log coordinates one even has $C/\sqrt{X_k}$ times the integral of the Euclidean gradient. For detail use the Neumann diffusion with generator $\Delta-\nabla S_*\cdot\nabla$, where the Hessian is at least $\lambda=c X_{k^+}$. If $P_t$ denotes its semigroup, the Bochner identity and convex boundary give $|\nabla P_t b|^2\le e^{-2\lambda t}P_t|\nabla b|^2$ by applying the parabolic comparison to the gradient square. Integrate $2P_s|\nabla P_{t-s}b|^2$ from $0$ to $t$ for the variance to obtain
$$
           |\nabla P_t b|\le
             \sqrt{\lambda/(e^{2\lambda t}-1)}\|b\|_\infty .
$$
This bound integrates in $t$ to $C/\sqrt\lambda$. Integrate by parts against $g$ in the representation of $b-\bar b$ by $-\int_0^\infty\partial_tP_t b\,dt$ and take the supremum over $b$. The product corners can be treated by smooth convex exhaustion of the balls' product on the slightly larger regular chart. The bound passes in the integral inequality by bounded approximation. For Haar factors use the compact group version of (5), obtained by averaging differences along translating geodesics of length at most the diameter. Sum by telescoping the independent coordinates. The forest coordinate changes use products of bounded length at this one step. Inactive choices are integrated with independent uniform law. The first-norm inequality passes to the actual restricted density by comparing with its shortened version and using double copies to centre. It applies also to functions taking values in a space of integrable densities, by integrating the scalar bound in the other variable.

At any step after a chord, all the conditional kernels under consideration have densities relative to the original marginal of $E$. Their derivatives can be taken by the last product chord. At fixed $V$,
$$
         \partial_e L_k(V,dz)
          =\mathbb E[(s_e-\bar s_e(V))L_{k^+}(U',dz)\mid V] .     \tag{6}
$$
In fact the forward step is conditionally independent of all earlier variables given $U'$. To bound (6), keep the passing part of the conditional integral just used. This amounts to disintegrating on the held data, and inside their passing set integrating the product of reference balls with the actual density. All restrictions on a varying link are its own ball. The complement costs $C K\mathbb E[w 1_{\rm fail}]$ in integrated variation by the score bound and the marginal identity for $L_{k^+}$. Here and below the event can be chosen using $U',V$ and the current transition variables. By (4), replacing the conditional mean of the score on these balls by $\bar s_e$ costs $C e^{-c l} p$. For its centred part subtract the local conditional mean of $L_{k^+}$, use $|s_e|\le CK$, then (5). The new derivatives are only on input links within $C l$ output units of $e$. After averaging one obtains
$$
       J_k(e)\le K^C\sum_{f:\ d(f,e)\le C l a_k}J_{k^+}(f)
                 + K^C \mathbb E[w 1_{\rm fail}]+C e^{-c l}p .    \tag{7}
$$
All failures outside the nested estimate here have probability $O(e^{-c K^2})$ by the simultaneous sparse count in the reverse calculation. This argument keeps the weight $w$ in the cost of a failure at the actual step. The direction of the derivative in (6) may depend on all the observation data in taking variation. No independence of that direction and the links on the chart was used.

The same reasoning gives a comparison for a bounded reading of an array $A'$ in the input, with the outer coordinates as parameters. Use the union of its $C l$ neighbourhoods for the product and a buffer. For fixed $V$ replace the conditional integral of $L_{k^+}(U',dz)$ times the reading of $A'$ by $L_k(V,dz)$ times a probability kernel on $A'$ determined by $V$ in the enlargement. For this kernel one can use the interior marginal in the shortened integral with prescribed reference values in the buffer and restored Haar factors. It can also be defined by fixing admissible held values with the prescribed local $V$ and integrating in the balls, with default values where no comparison applies. The log ratio argument before (4) makes the interior marginal independent of the choice up to $C e^{-c l}$ in variation. Concretely the shortened terms intersecting the variables of integration are read in the enlargement with a further margin, so no measurable choice of exterior completion is needed. To control the replacement first subtract the conditional mean of $L_{k^+}$ on each product using (5), then use the comparison of its interior marginal, then restore the discarded parts in $L_k$. The integrated variation with weight $w$ costs at most
$$
 K^C\sum_{f:\ {\rm dist}(f,A')\le C' l a_k}J_{k^+}(f)
                   + K^C\mathbb E[w 1_{\rm fail}]+C e^{-c l} p . \tag{8}
$$
No smoothness of the reading is required. The product comparison is for full interior arrays, so the price here has only the polynomial patch count. This also holds for disconnected prescribed regions, by using distance to their union and defining the shortened reference integral on the enlarged union.

## The starting scale and propagation

Choose $k_0$ finer than $i$ by $O(\log K)$, with $a_i/a_{k_0}$ of order $K^{180}$, using the reached levels. Take $C_0$ large enough, also for the earlier steps of the nested estimate. At this grid [the global reverse sampler (10)–(11)](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) gives the product replacement in (3) within error $e^{-cK^{3/2}}$ before weighting, with radii bounded by $C K^{60}a_{k_0}$. This uses the two disjoint sets of seeds for $A_0$ and $E$. One may restore the true $L_{k_0}$ by the joint variation estimate. At each link of the enlarged $A_0$ still separated from $E$, the sampler gives a kernel for $E$ independent of that link with the same integrated error. Its derivative is zero, and
$$
                    J_{k_0}(e)\le C e^{-c' K^{3/2}} .
$$
Indeed difference $L_{k_0}$ at distance $e^{-c' K^{3/2}}$ in this link. The marginal density ratios there are bounded by $\exp(C K e^{-c' K^{3/2}})$, and the second derivative of $L_{k_0}$ in variation is at most $C K^2$ pointwise by the chord formula. Take $c'$ small. This step works also for (1) alone.

Iterate (7). The cumulative range in physical coordinates is bounded by $C l a$ by geometric summation, and the multiplier and counts together cost at most $\exp(C\log^2 K)$. Apply (2) of the nested calculation conditionally on the microscopic field for every local failure, and keep the much smaller global failure term separately. This gives (1). For (3) start with the product comparison at $k_0$, carry along the true future transition, and use (8) at every following step, keeping $L_k$ exact. Each earlier approximation is carried by a probability kernel and costs at most its previous weighted variation, since $w(z)$ is unchanged. The input to (8) is the enlarged array of the preceding approximation. Its new enlargement still has polynomial count in step units, even at $k_0$. Use (7) and the same bounds for (8). The total physical enlargement including the initial sampler fits the stated one.

For gauge invariant readings of $A_0$ average the resulting kernel over all site changes on $V_i$ in its argument region. In fact the joint law of $V_i,E,A_0$ with the reading averaged in its own raw frames is invariant under these changes: they lift to site changes on the microscopic field away from $E$. The product of $\mu_i$ and the true $L_i$ has the same invariance. Averaging contracts the integrated discrepancy with $w$ unchanged. If raw outcomes of $A_0$ are wanted, first reduce to the readings averaged under its site gauges and finish by restoring independent site frames, which is exact for its joint marginal with $E$ whenever their incident vertex sets are disjoint. At the intermediate step this convention amounts to comparing the invariant quotient of $A_0$ jointly with $(V_i,E)$ in (3). The raw version with $V_i$ retained uses the unaveraged kernel. This distinction is needed because retained frames on $V_i$ can be shared with the raw data.

The argument uses only an upper weight on the remote observation in its total variation statements. In particular the error for a rare exterior event consists of a small multiple of its probability, its **joint** probability with a local charge, and the very small absolute remainder in (2).
