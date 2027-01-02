# Comparing two spatial computations across a growing number of scales

Use the quotient reconstruction and the schedule in [the spatial bridge](YM4_Spatial_Bridge.md). Make a second computation $Z_i^0$ on the entire microscopic quotient row with the **same** spatial block rule on all common steps. On the initial finer grids outside the opening use identical randomised site gauges. The full computation can use ordinary spatial steps up to the first common grid, taking the schedule of [the spatial estimate](YM4_Spatial_Proxy.md) for this part. In particular the full computation does not need the sphere to decide any link values. Write $Z_i^1$ for the computation from the two sides alone. It may start by the less accurate observation of the relative frame in the bridge construction. The true forward IV history is the same for comparison with both computations.

Suppose $i\to\infty$ and $(k-i)/\log k\to\infty$, with $k$ the index of the bridge. One may instead take the cutoff limit first at each fixed $i$ and then $i\to\infty$. With the site alignments from the two constructions,
$$
     \sup_e\mathbb E_\mu
       \left\| (Z_i^1)^{h_i^1}(e)-(Z_i^0)^{h_i^0}(e)\right\|^p
                                  \le C_{p,N}i^{-N}                \tag{1}
$$
for every fixed $N$ and fixed even $p\ge8$ at all sufficiently late cutoffs. Constants can depend on the fixed exponents and the fixed period. Unlike the individual errors against the four-dimensional field, the difference has no fresh fluctuations from the transition. Both comparisons here are in the adjoint group. At the end one may apply the bounded change of density for the selectors.

## Deterministic derivative at the flat pair

Use a common jump from $j$ to $l$ with $b=a_l/a_j\asymp j^\delta$. Start in the aligned representatives of the two inputs. For given nested true connectors $\Gamma$ the aligned output on each pair of spatial blocks is a function of the aligned input and these connectors alone on the following open set:
$$
          \max(\|W_e-1\|,\|\Gamma(y,x)-1\|)<c b^{-C_0}.            \tag{2}
$$
Here $W$ denotes either aligned input in the same true frames and the powers are fixed. The output function has first and second derivatives bounded by $C b^{C_0}$ on a slightly smaller set, increasing $C_0$ first. Its derivative in $W$ at the trivial pair is $T_b^3$ in left tangent coordinates.

To see this, multiply the site minimiser of [the spatial step](YM4_Spatial_Proxy.md#a-spatial-step) on the right by the inverse input alignment, and fix one of its sites to identity by a common left change. It minimises the internal squared chord for the aligned data. If the inputs lie within $\eta$ of identity, the competitor with constant matrices gives squared energy at most $C b^3\eta^2$. Sum the link distances on paths from the fixed site and use Cauchy–Schwarz. Every site matrix of a minimiser lies within $C b^2\eta$ of identity. At flat input the Hessian in the free log coordinates is a positive multiple of the Dirichlet graph Laplacian with just the one site fixed. Its least eigenvalue is bounded below by $c b^{-4}$, since any site value is a sum along a path of length $O(b)$ and there are $b^3$ sites. The Hessian changes by at most $C b^2\eta$ on the enclosing coordinate balls by finite degree. Take $C_0$ large. Strict convexity on that product proves uniqueness in the fixed frame, and implicit differentiation twice gives polynomial derivative bounds by the inverse, the bounded local derivatives and site counts. The final alignment by the projected mean of $\Gamma G^{-1}$ removes the free left change exactly. Both tubular projections are in their smooth neighbourhoods by the same estimates. This proves the asserted dependence and regularity with arbitrary measurable choices on the remaining inputs. Finally differentiate the plane-mean calculation in (2) of the spatial estimate at the trivial pair with $\Gamma$ fixed. The block mean of the infinitesimal site change is zero and its successive plane differences are the incoming normal plane means. Hence the output derivative is precisely the triangular translated-segment average. This also follows by taking the first-order term of that estimate for trivial true links and connectors.

## Estimate on the common steps

Use only the steps after the fixed number of jumps required in the bridge to reach (1) there, so both aligned inputs have the high moments of that estimate. Define $D_e$ as their chord difference on a link and $t_j=\sup_e\|D_e\|_p$. In a coordinate tree of the true $V_j$ about the two blocks, except with probability smaller than every inverse power, the two input arrays and the common nested connectors lie within $j^{-1/16}$ of identity for all sufficiently late $j$. For the true data this follows from the shrinking threshold and the bounded path comparisons along the jump; the powers $b^C$ fit by taking $\delta$ small. For the aligned inputs use the individual estimate (1) with arbitrarily high fixed moments and $X_j\ge c j^{1/4}$. The region has a polynomial number of sites. No bound on the chance of roughness conditional on the size of the difference is required.

Take $\delta$ small enough for a spare margin in (2). Taylor between the inputs with the *same* connectors gives on this good event the bound for their output difference at one link
$$
      \left|T_b^3 e\right|+
                   C b^C j^{-1/16}\max_{\rm pair}D_e,\qquad
       e_e=\Pi\left((Z_j^1)^{h_j^1}(e)
                     ((Z_j^0)^{h_j^0}(e))^{-1}\right),           \tag{3}
$$
up to a fixed metric factor. Indeed the error from replacing a coordinate difference by its left Lie projection is at most $C j^{-1/16}D_e$. The uniform second derivative bound applies to the full segment of the two small inputs. This gives an error proportional to $D_e$, without the squares of the individual errors as independent terms. Bound the output difference by the group diameter on failure.

The Lie readings in (3) are covariant at the starting sites. They use histories and auxiliary data only inside a bounded neighbourhood of their own spacing, since the two computations have the locality verified in the spatial and bridge estimates. The [spatial sum bound (1)](../04-Wilson-RG/YM4_RG_Local_Sums.md) with weights of first norm $b$ and second norm at most $b^{-1/2}$ applies in the indicated frames. Use the moment bound $C t_j$ in that result, with the negligible error depending only on the diameter. For the maximum in (3) use $C b^{3/p}t_j$. Thus, decreasing the fixed $\delta$ if needed, for every $q$ we have
$$
                         t_l\le b^{-1/4} t_j+C_{p,q} j^{-q}.       \tag{4}
$$
The choice of exponent $\delta$ does not depend on $p,q$. In particular using higher moments to bound the bad event in this argument does not require changing the observations.

For every fixed $q$ the accumulated last terms in (4) are bounded by $C'_{p,q}i^{-q}$ by the geometric sum of the contractions, since $j\ge i$. The first term transported through all the common steps has a factor bounded by the inverse fourth root of their entire mesh ratio. The preparation and finite number of starting jumps cost $O(\log k)$ indices. Thus this last factor is smaller than every fixed inverse power of $i$ in the stated range. At fixed $i$ it tends to zero first. This proves (1).

## Consequence on joint data

For any deterministic list of at most $i^s$ spatial output links, one can simulate from $S_0$ the full-row reconstruction on that list with independent smooth noise of radius $i^{-s'}$ per link and independent Haar site gauges, for any fixed $s,s'>0$. The joint variation error with the microscopic field is smaller than every fixed inverse power. Indeed the site randomisations allow the two alignments in a comparison of the kernels at fixed data and reconstruction seeds. Use a central radial smooth approximate identity of the stated radius on the group. Its translated density changes in first norm by at most $C i^{s'}$ times the centre distance in the chord metric by integration of first derivative norms. The product comparison costs at most the sum of these errors. Apply (1) with sufficiently high power and integrate. The side algorithm uses its own independent seeds and does not observe the alignments. A bounded gauge-invariant table with polynomial Lipschitz bound in the sum of link distances needs no smoothing.

This comparison is between the two **spatial** computations. In particular a term depending on a fixed positive-time packet in the true history cannot be replaced by such a table merely by counting its marked links.
