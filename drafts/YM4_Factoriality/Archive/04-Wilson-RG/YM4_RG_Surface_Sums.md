# Sums on a physical surface, including field-dependent score directions

Use the fixed-period unselected IV history, its strength bounds and [the local sum estimate](YM4_RG_Local_Sums.md), allowing auxiliary independent seeds at specified grid positions. Spatial locations below are within a bounded number of grid layers of a fixed bounded Lipschitz graph with bounded slope in a finite collection of charts, with the sphere included. The same proof applies to positions on a full three-dimensional spatial section. Write $s=2$ or $3$ for the corresponding dimension. With mesh $a_i$, a patch of side $h$ in physical units for $a_i\le h\ll1$ contains at most $C(h/a_i)^s$ positions, and the set is covered by at most $C h^{-s}$ such boxes. Fixed polynomial multiplicity and a thickness growing by a fixed power of $i$ are allowed by the estimates below.

Take real or complex scalar readings $A_e$ bounded by $i^C$, each formed from fields and seeds in a neighbourhood of radius $i^C a_i$ of its assigned point on the initial section, at grid $i$ or at any finer levels. The functions may be different at every position and may change at every cutoff. Take them invariant under site gauges on these histories, with equivariant changes of auxiliary seeds preserving their law. For every fixed $N$ and fixed even $p\ge2$, for deterministic weights $|c_e|\le i^C a_i^s$,
$$
       \left\|\sum_e c_e (A_e-\mathbb E_\mu A_e)\right\|_{L^p(\mu)}
                                                       \le C_{N,p} i^{-N}.
                                                                    \tag{1}
$$
One can multiply the whole expression for each of the patches in a partition into sufficiently large polynomial boxes by a separate arbitrary random variable bounded in $L^{2p}$ by $i^C$, still obtaining (1) for the sum. The polynomial box exponent for this version can depend on $N,p,C$. The variables multiplying the patches need not be local. Fixed bounded changes of probability may be made after the estimate. In that case one may replace the deterministic means by the new means, centring before the patch multiplications.

### Proof

First note the scalar version of (1) in the local sum calculation. For bounded invariant readings localised to a fixed multiple of the current spacing at each site, take true centring in the original law. Conditional localisation, the reduction to the local cycles and the independent-copy estimates (7)–(9) there apply with no root transports for a scalar. The proof there by the difference of two independent lists gives the bound on the centred sum. No assumption on the original means is needed. In particular, with current mesh index $j$, side $b\asymp j^\delta$ for a sufficiently small fixed $\delta$, and a box of side $C b$ in current units, the $p$-norm of the centred sum with weights $w_e$ is at most
$$
        C_p b^{3/40}\|w\|_2\,\sup_e\|A_e\|_p
                       +O_q(j^{-q})\|w\|_1\sup_e\|A_e\|_\infty      \tag{2}
$$
for every $q$. The colour exponent uses only that the positions are on the three-dimensional section with bounded multiplicity. For a packet of sites off that section their supports can be assigned to its section if each reading uses only a bounded number of layers in current units.

Group first to mesh $a_j$ with $a_j/a_i\asymp i^{C+2}$, so each grouped reading, including its original supports, is local in $a_j$ units. In the first grouping divide the weighted sum in each box by $a_j^s$. Its supremum and $p$-norm are bounded by $i^{C'}$ by the local count, including any of the polynomial multiplicities. Subtract the corresponding mean. The index $j$ differs from $i$ by $O(\log i)$ and the resulting array is a local function of finer histories of precisely the type in (2). Use nested boxes of the reached grid and restrict centres to their spatial section. A convention placing each site within a bounded number of current spacings suffices.

Make a fixed number $n$ of jumps, each of ratio $b$ comparable to $i^\delta$, decreasing the grid index by $O(\log i)$ at a time. At a jump take the sum of the preceding readings in the box, divided by $b^s$. Each term remains centred. Each new reading is local in its own units, since all original dependencies remain within the sum of the preceding physical radii and a fixed multiple of the new one. Their suprema are bounded by $C_n i^{C'}$ throughout. In (2) the weights have second norm at most $C b^{-s/2}$ and first norm bounded. Hence the supremum of the $p$-norms of the new readings is at most
$$
            C_p b^{3/40-s/2}
                  \sup_{\rm preceding}\|A_e^{\rm preceding}\|_p
                                +O_q(i^{-q})C_n i^{C'} .
$$
For fixed $n$ all these estimates are on grids with index $i-O_n(\log i)$ and hold independently of the earlier cutoff. Take $n$ large enough for the desired inverse power, then $q$ large. Undo the last division by multiplying by $a_{\rm last}^s$ in each last box. The sum of these factors is bounded, so the triangle inequality over the entire physical surface proves (1). The assertion about random multipliers follows by using $2p$ in the same proof and Hölder on each last box, increasing $n$ for the additional polynomial. A bounded tilt and the corresponding re-centring cost at most fixed factors in these box estimates.

## The score application without strength normalisation

Let $Y$ be an observation obtained by independent right chord draws $Y_e=Y_e^0 N_e$ with strengths at most $i^C$ on the measured grid, possibly on a different grid at polynomial mesh ratio. The centres must be functions of histories local within $i^C a_i$ through the finer grids, as in (1). Let $\mathcal H\subset\mathcal G$ be two observations made before these final draws. Include any independent observed seeds in both. The centres may use unobserved variables. Let $p_{\mathcal H}$ and $p_{\mathcal G}$ be the two conditional densities of $Y$. For local covariant coefficients $u_e(Y,\mathcal H)$ with $|u_e|\le i^C$, possibly using the actual noisy values of their own links, we have
$$
  \left\|\sum_e c_e\, u_e\cdot
       \nabla_e\log(p_{\mathcal G}/p_{\mathcal H})(Y)\right\|_{L^p}
                                          \le C_{N,p} i^{-N}.       \tag{3}
$$
The locations and deterministic weights are as in (1); the amplitudes of a coarser grid spacing to power $s$ change the bound only by a polynomial. The same allowed per-patch random multipliers can be used if they are measurable on $(Y,\mathcal H)$. After the scalar comparison one can pair (3) with an arbitrary bounded reading, even a nonlocal one.

In fact let $s_e$ be the left score of its own final chord at $Y_e$. Then $A_e=u_e\cdot s_e$ is a bounded local scalar with polynomial bound, including all its dependence on the same noise. There is no derivative on $u_e$. The left random variable in (3) is the difference of the projections to $(Y,\mathcal G)$ and $(Y,\mathcal H)$ of $\sum c_e A_e$, by differentiating the final normalised kernels. The two projections of every deterministic mean cancel, including when multiplied by a common measurable patch multiplier. Apply (1) and conditional contraction. This also proves the selected version with its own projected laws.

For the observation of [the aligned-end calculation](../08-Currents-and-forces/YM4_Side_Score.md), one can use the **original** comparison gauges from the local history for this calculation, in place of the new conditional draw in that note. Locality then holds for every centre by construction: the spatial estimator, its comparison frames, the static spatial connector averages and the reflected map are all local at polynomial ratios. Take $\mathcal G=(\mathcal R,\xi)$ and $\mathcal H=(S,\xi)$, and local invariant contractions of the scores as above. No equality of the two choices of observation as joint experiments is used. Formula (3) is based solely on the final chord disintegration and the local sums, so it needs no derivative comparison at fixed alignment. It also applies directly with the ordinary IV final chord at the original reached grid and its actual preparations, after truncating the drift computation for the local reading $s_e$ only. In this latter use the truncation error in the score is at most $C i e^{-c i^2}$ per link by the weighted drift comparison, and the true projection identity is used before approximation. The fine input pin observations must precede the last chord as stated.

The bound is for normalised sums with local coefficient rule, even if a common coefficient is chosen separately for every large patch using the entire observed field. A separate nonlocal choice at each link need not have that property.
