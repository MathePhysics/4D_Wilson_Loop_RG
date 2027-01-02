# Uniform periods for the patch estimates

The [separated-patch bound](OPE_RG_SEPARATED_PATCHES.md) and the [high-accuracy replacement](OPE_RG_RETAINED_ACCURACY.md) used a fixed final quotient when bounding the scalar denominator. Here we remove the dependence of the constants on large periods for the shrinking configurations needed in [the logarithmic-distance argument](OPE_RG_LOG_DISTANCE.md). This permits choosing the grids and their finitely many moving centres first, then the period, then the original cutoff.

## 1. Scope

Fix the expansion centre $x=ae_0$ native. Restrict the periods $T=2L^l$ to a tail with $T/2>a+1$. The following two estimates hold with a common constant for all such periods, in cutoff upper limit at each fixed retained grid.

1. In (1) of the separated-patch note one may use any centre $x'$ on grid $j$ in an $o(1)$ neighbourhood of $x$, including an allowed shift depending on $j$. Measure the output column at $x'$. In the microscopic version use a microscopic vertex. The patch parameters and powers stay fixed. In particular for the retained grids the bound is uniform over all the finitely many such centres at each index.
2. In (2) of the replacement note take the group of positions at vertices of grid $b$, all in an $o(1)$ neighbourhood of $x$, with the stated internal separation and $b=o(j)$. The fitted representatives used there can be kept unchanged.

Only the constants are uniform here. We need no assertion about how late the cutoff must be as $j$ changes. For the limits below write $\sup_T\limsup_{K\to\infty}$ in this order.

## 2. What is put in the cell

For the first assertion do the conditional Haar approximation on the original working period, prior to any shortening. Its conditional density bounds depend on the link count and strength, uniformly in the period. Thus the error and the absolute coefficient and chart bounds of [Sections 2–3 of the patch proof](OPE_RG_SEPARATED_PATCHES.md#2-removing-the-dependence-on-the-positions-from-the-initial-bound) are uniform. In particular we only shorten a polynomial of controlled chart norm with its matched subtraction. We never infer that the original Borel function has the same mean absolute size on a different period.

For each basis product in that proof take its difference from the ordinary matched column. Call the resulting microscopic function $D$. Use conditional expectation given the microscopic field for the retained part. The numerical coefficients from the working period are fixed throughout. Alternatively take $D$ to be one term of the difference telescope (5) of the replacement note, again with the indicated pullbacks. In the latter case at least one slot is a difference in each copy of $D$.

Here are the support and covariance details needed for shortening.

* Cover calculations use the same strength and scalar choices on the periods in a given history. The scalar finite corrections are computed on each quotient. These do not change the parameters of the noise law. In [P, lines 345–364](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L345) the mean on each link is specified by a fold about that link followed by the **cover** formula. The deterministic rules and the seeds used at each step read just their recorded neighbourhoods. Thus the pullback as a function of old links is the same local function on every period on which the entire dependence region embeds. Its successive radii add to $C_M s_j(1+\log(2+j))^2$ by [P, lines 368–373](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L368). This applies to a whole group of links by taking the union, whether or not their regions overlap.
* The pullbacks commute with the retained translations and the coordinate reflections of the straight construction. One can first translate each cell bound through a common vector of the grid retaining the group. At the fixed comparison end use a grid fine enough to retain the new centre of the aligned array. For the first assertion translate $x'$ to the aligned site by a multiple of $s_j$. The calculation at $q$ and below is then taken in the frame with that site as origin. The estimates of the separated-patch proof in this case define the matched coefficients **in that aligned frame**. Only the resulting ordinary stencil is then translated back to $x'$. For the second assertion the whole group is translated by a multiple of $s_b$, so all positions are retained through $b$. Use actual reflected copies of stencils and coefficients. If a parity change affects the convention of a control, carry its reflected choice on that copy as in [P, line 1431](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1431).
* In every array used below, different copies have a fixed positive separation. Hence the products of their conditional pullbacks equal the joint evaluations on the retained field after averaging the seeds, by disjointness of their dependence regions. Within a product in the second assertion the same fact for different slots uses $b=o(j)$. Within a patch in the first assertion we always keep the joint evaluation, without a factorisation requirement.

## 3. The pressure cost and final integral

Take a fixed spatial and temporal cell side $d\leq1$ a power of $L$ smaller than $a/4$, dividing $a$, and use a common grid translation so $x$ and its mirror point occupy distinct cells with fixed margins from all faces. For instance choose the same relative offsets nearest the midpoint on the mesh $d/L$. At late grids the whole function and its reflected copy have room. Apply [P's mixed reflection inequality](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1310) to the two occupied cells. This bounds the squared reflection norm by the product of the two individual cell roots. In each such root separately choose an aligned interior subcell of fixed side $d'=d/L^h$ as in [P, lines 1356–1369](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1356), using the actual stencil and its enlargement. The subcell origins are chosen on the appropriate retained meshes. For the first assertion align about $x'$ and for the second about $x$. This changes no relative placement in the test being estimated.

Shorten each resulting reflected array to the **fixed** side $T_*=2$, with $(2/d')^4$ cells. Indeed [P, equation (M4)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1304) gives
$$
 \mathfrak n_{K,T,d'}(D)
 \leq \exp\big((d')^4(p_K(2)-p_K(T))\big)
                            \mathfrak n_{K,2,d'}(D)\; .
$$
The pressure factor is bounded in cutoff upper limit uniformly on the chosen periods by [P, lines 1312–1319](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1312). The exponent of the array root is now fixed independently of $j$ and $T$.

Repeat the fixed-quotient proof on this many copies. In the first assertion choose the end $f$ so all copy centres fit the separation and control requirements there. The cover matching gives the error unit $U a_1^k$ in **each** cell. The earlier mixed rows carry $e^{-c_{d'} L^q}$ for a connection between cells, so the fixed power losses and the change of units for all copies are absorbed. The fixed number of owners per cell in the raw estimates may be kept uniform using the separation of distinct copies on all grids down to $f$. The terminal bound after extraction is $C(U a_1^k)^{(2/d')^4}$. Taking its root gives (6) of the separated-patch note.

For the second assertion every copy contributes at least one slot with the gain $a_1^k$ from (4) of the replacement note. The number of distinct groups is fixed, the groups remain macroscopically separated, and their internal slots are separated through $b$. From $b$ to a fixed $f$ use the crude bounded-slot rule, keeping distinct groups spatially separated in grid units and allowing bounded multiplicity within each. The cost is $L^{C_D b}$ per copy, with constants depending on the fixed array. The original proof absorbs this by $b=o(j)$. The terminal mass bound now uses only side two. Taking the cell root gives the same (6) there with constants independent of $T$.

Finally sum the normalised basis products in the first assertion using their absolute budget. In the second use the finite product telescope. This proves both uniform versions. $\square$

The role of the fixed physical margin is essential here. The proof does not shorten a signed sum by shifting its individual gaps, and it does not assert a uniform bound on the probability density at the moving grid. It first controls a fixed array of differences and only then uses the pressure comparison.
