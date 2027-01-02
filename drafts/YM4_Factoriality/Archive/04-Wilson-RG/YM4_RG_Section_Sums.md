# Summing local readings on a whole three-dimensional section

The volume-normalised estimate in [the surface sum calculation](YM4_RG_Surface_Sums.md) can be strengthened by a power of the **physical number of sites**, using a mixed-scale history count. The exponent below is sufficient for the size of a variation lifted from a fixed scale in [the boundary current calculation](../05-Core/YM4_Core_Row_Response.md).

Take the actual positive straight Wilson history in a fixed compatible comparison period, and use the mesh $a_i$ and the unselected marginal $\mu$ as in [the local sum lemma](YM4_RG_Local_Sums.md). At sites $x$ on a spatial section let $A_x$ be bounded scalar readings of the field and the history from the microscopic end down to $i$, with independent local auxiliary seeds allowed. Their dependence is inside distance $i^C a_i$ at every finer level, and $|A_x|\le i^C$ with a fixed $C$. A polynomial number per site is allowed by combining them there. Use invariant readings, including readings invariant under the joint action on the associated auxiliary seeds. No translation agreement of the rules is required. There is an $\eta>0$ such that for each fixed $p<\infty$ and all late $i$,
$$
        \left\|\sum_x c_x (A_x-\mathbb E_\mu A_x)\right\|_{L^p(\mu)}
                            \le C_p e^{-\eta i},\qquad
                             |c_x|\le i^C a_i^2.                  \tag{1}
$$
The sum can be on any subset. Constants are independent of the finer cutoff. Fixed positive bounded selection may be applied afterwards, also with re-centring. The weights are deterministic. A form with random factors on physical patches is given below. In particular the weight per site is the **square** of the spacing for a sum of three-dimensional extent. A per-link estimate, even to every inverse power of $i$, would not suffice at that weight.

## More than one averaging step on a short cube

Use two independent copies of the entire experiment. All assertions of the local sum calculation for centred scalar readings hold on this product with any fixed number of copies. In detail localise the histories independently, with at most their number times the variation error. The cycle matrix in (3) of that calculation is a direct sum with the same spectral and off-diagonal bounds. The integration by parts fields act on one copy each. Thus the product system has (4)–(7) there, with the same proofs and polynomial bounds. The mixing (9) acts on the concatenated reading of the two configurations at a site. The rest of the proof is unchanged, using centring by subtraction or the independent-pair argument. We use the product law here because an odd clipping of an antisymmetric reading has mean zero on **every** comparison period, independently of the geometry of its support.

We detail a consequence. Take an index $j$ in a fixed interior fraction of $i$ and a region of side $C_0 d$ in sites of that grid, where $d$ lies between two fixed small positive powers of $j$. On the microscopic torus of side comparable to $d a_j$, with a fixed enlargement for support margins, suppose there are at most $C_1$ bounded antisymmetric readings per spatial $j$ site. Each is bounded by one and uses histories at $j$ or finer levels only inside a fixed number of $j$ spacings. Their sum over the region satisfies
$$
                  \left\|\sum_z H_z\right\|_{p}
                                          \le C_p d^{7/4}.        \tag{2}
$$
The claim allows deterministic omissions, arbitrary site rules and fixed shifts of subgrid phases. Choose the upper power for $d$ sufficiently small before the moment order. The same statement holds on any larger compatible torus. We give the count, including room for the volume restriction.

From the verification in [the short-cube calculation](../06-Spatial-reconstruction/YM4_Spatial_Global.md#verification-on-the-large-and-small-periods), the centred local sum bound with box size $u$ needs a period in current units at least $C u^{A_*}$ with a fixed $A_*$. Both the exponent $A_*$ and the upper limit on the power of $j$ in $u$ are independent of $p$. Indeed one can use analysis radius $u^{A_*}$, increasing $A_*$ for the finitely many counts in the good-event differential inequality, then decreasing the power of $j$ for its Taylor errors. This also works on the product law, on extending $A_*$ by a fixed factor. In (2) of the surface sum proof the gain for a local scalar average on a whole three-dimensional cube is $u^{-3/2+3/40}$ in $p$-norm, up to a fixed factor, plus an arbitrarily small inverse power times the original supremum.

Choose a large fixed integer $n_0$ with $0.90 A_*/n_0<0.04$. Group into cubes of ratio comparable to $u=d^{0.90/n_0}$ on each of $n_0$ successive jumps, using compatible reached grids. Each average is the sum divided by the **cube** of its actual ratio; omitted entries are zero. The new reading is a function of the finer histories in a bounded multiple of its own spacing with zero mean by antisymmetry. Each application of the local comparison therefore uses the actual marginal at the coarser index just reached. This index differs from $j$ by $O(\log j)$ at most. Even on the smallest period, the count remaining at the last jump is at least $c d^{0.10}$ in each direction. This exceeds the required $C u^{A_*}$, with fixed rounding constants. All radii and ratios have the required positive lower powers. The $p$-norm bound on each grouped average after these jumps is at most
$$
        C_{p,n_0}\,d^{-0.90(3/2-3/40)}+O_q(j^{-q})
$$
for any fixed $q$, by induction keeping the bounded supremum for the negligible term. Sum the last boxes by the triangle inequality, restoring the volumes. Since $3-0.90(3/2-3/40)<7/4$, this proves (2). A finer starting phase of a local rule need not be periodic on the short torus; it is specified on its support and compatible grid levels are used for the actual Wilson transition.

## The evolution of the sums

Absorb the deterministic coefficients and polynomial bounds by setting
$$
                 H_x^0=i^{-C'} a_i^{-2}c_x(A_x^1-A_x^2)
$$
for two independent copies, with $C'$ large enough for a uniform bound one. Take real and imaginary parts separately. Divide the spatial section by nested centred blocks of reached mesh ratios. At a jump from index $j$ to a coarser index $l$ of ratio $b\asymp j^\delta$, with $\delta>0$ sufficiently small, set
$$
                          H_y'=b^{-2}\sum_{x\in B(y)} H_x .        \tag{3}
$$
Each current value is antisymmetric in the original two copies and uses only the microscopic data and histories down to the original $i$, in the corresponding cell enlarged by the original support. Its worst possible growth at a jump is $b$ times the largest input magnitude. There is no a priori uniform bound on its value after many jumps.

Use the following three mesh ranges. Up to a starting index $j_+=i-O(\log i)$, move far enough that $a_{j_+}/a_i$ exceeds $i^{C+10}$, taking the initial grouping in (3) with this polynomial ratio. The input dependencies are then local in $j_+$ units, and the bound on the grouped array is polynomial in $i$. For the counted range take the jumps down to $j_-=\varepsilon i+O(\log i)$, with a fixed small $\varepsilon>0$. A final incomplete jump is immaterial. We may start the count a fixed fraction below $i$ instead, but will use that $j_+/i\to1$. All current stencils have bounded radii in their own units. The local functions in (2) at all later stages use the underlying history at $i$ or finer levels only.

For the application of microscopic reflection positivity truncate the drift computations of the original histories at every step $k\ge i$ to radius $k^3$ in the output units, before forming the bounded local readings. This changes the joint path laws in variation by $O(e^{-c i^3})$ by the [normalised log comparison](YM4_RG_Side_Marks.md#forward-law-and-constant-probability-of-copying), with the power three in place of two. Indeed the sum of the per-step log estimates is bounded by $\sum_{k\ge i} e^{C k} C k e^{-c k^3}$. The total new microscopic dependency radius is $C i^3 a_i$ by geometric summation. This is also a bound for each independently generated truncated copy that uses the actual choices and uniform seeds and samples its centred chord variables locally. On every shortened cube in the argument the same comparison applies, with the count at most $e^{C k}$ at step $k$. When estimating (2) for clipped readings on the shortened cube we may therefore return to the true history with negligible error. The actual functions used in (2) depend on the true field arrays in the same assigned boxes, including bounded neighbourhoods of the earlier defining sites. Truncation is used to assign microscopic supports for the simultaneous count, never to change the underlying law in the moment estimates.

### Exceptional jumps

At a site of (3) call the jump exceptional if
$$
       |H_y'|> b^{-\alpha}M_y+e^{-i^2/2},\qquad
            M_y=\max_{x\in B(y)}|H_x|,\qquad \alpha=1/10 .
                                                                    \tag{4}
$$
Fix any point $p$ in the block, for example the endpoint of a finer dependency path. If (4) occurs, a dyadic $t$ between $e^{-i^2}$ and $e^{C i}$ can be chosen with $M_y\le t<2M_y$ after enlarging the fixed upper constant. This follows by the deterministic growth bound at every jump. There are only $O(i^2)$ such deterministic possibilities. Use
$$
             D_x(t)=\max(-1,\min(1,H_x/t)).
$$
Then the sum of these clipped variables has absolute value at least $\tfrac12 b^{2-\alpha}$. For each fixed $t$ these are bounded local **antisymmetric** readings on the shortened cube as well, however large the factor $1/t$. The comparison of their probabilities uses variation, with no sensitivity constant depending on $t$.

Ignore sites within $C_2 b^{1/10}$ of $p$, at cost $O(b^{3/10})$. Group the rest by dyadic distances $d$ between a fixed multiple of $b^{1/10}$ and $C b$. In each annulus partition the sites into a bounded number of pieces in boxes of side at most $c_2 d$, for a sufficiently small fixed $c_2$. Intersect with the block and annulus before summing. At least one such piece has
$$
                 \left|\sum_{x\in\text{piece}}D_x(t)\right|
                                  \ge c b^{2-\alpha}/(1+\log b).  \tag{5}
$$
The support has a fixed margin inside a compatible microscopic cell of side comparable with $d a_j$, which can be taken much smaller than its distance from $p$. The added earlier stencil is $O(a_j)$. A fixed choice of the piece on twice such a cell has probability at most $i^{-q}$ for **any** prescribed $q$ at late $i$. Indeed (2) bounds its $p_0$-norm by $C_{p_0} d^{7/4}\le C'_{p_0} b^{7/4}$, and $2-\alpha>7/4$. Choose a sufficiently high fixed moment and pay the two truncated-history comparisons as above. This is valid at every deterministic clipping threshold. This annular use of cells of varying sizes is necessary in three spatial dimensions. Subdividing the entire block into regions of the smallest permitted size and adding their bounds would lose the gain.


In the locality statements, choice seeds for the IV maps are retained with their actual law. The final chord draws of those maps are included through the realised field entries. If an expression uses the centred final chord noise itself, it can be read from the input, output and centre; for use as a local reading first make its centre local to the specified accuracy. One does not compare two different deterministic identities for the same independent noise variable in total variation. Extra auxiliary seeds which are not involved in the changed transition may be kept in the comparison.

### Counting chains and summing the last boxes

Apply the mixed chessboard estimate (12) of [the spatial calculation](../06-Spatial-reconstruction/YM4_Spatial_Global.md#the-mixed-count) to the **product of the two original microscopic Wilson probabilities**. Reflection positivity follows by tensoring their two positive forms. Shortening the doubled system has twice the pressure cost, still $O(\log i)$ per specified cell by the same common stop comparison. Alternatively use the transfer with the tensor product of the two row spaces in the reflected array. Integrate auxiliary randomness separately in disjoint cells, keeping the two histories independent before the evaluation of the witness. One reflected factor on the shortened period gives the bound from (5), since the others are bounded by one. Thus each specified event, on its own scale, has chessboard norm smaller than every inverse power of $i$.

For any path through the nested blocks use its finest endpoint as $p$. Select a fixed fraction of any specified exceptional steps so they are at least four jumps apart. The finer witnesses and their cells are within the region deleted at every coarser selected step, since their outer radii are at most a fixed multiple of the spacing of their own output. The witness cells are therefore disjoint. Choose a common microscopic offset for the nested grids retaining a fixed fraction in cell interiors by averaging, as in the mixed count. This is a deterministic choice once the path and witness locations and sizes have been specified. The number of thresholds, distance shells and pieces per step is polynomial. Thus for every $q>0$ the probability of any specified $r$ failures on this path is at most $i^{-qr}$ in the truncated computation. The same sum of the bad-path probabilities transfers to the true joint histories with just one $O(e^{-c i^3})$ comparison.

There are at most $e^{C i}$ paths and allowed subsets of their steps, since the initial section has that many sites and the number of jumps is $O(i/\log i)$. For any fixed $\lambda>0$ the probability that some path has more than $\lambda i/\log i$ failures is at most $e^{-c_* i}$ for arbitrary prescribed $c_*$ by taking $q$ large. On the other event iterate (4) with the opposite inequality at good steps, using the maximum child at each, and $b$ times the maximum at bad steps. It follows that every last value is bounded by
$$
     i^{C'}\exp[-\alpha(1-\varepsilon)i\log L+C\lambda i+O(\log i)]
                       +i\,e^{-i^2/2+C i}.
$$
Take $\varepsilon$ and then $\lambda$ small enough that multiplying by the last count times $a_{j_-}^2$, at most $C\exp(\varepsilon i\log L+O(\log i))$, still leaves exponential decay. If the mesh exponent convention has a fixed conversion factor, use that factor in both exponents. Restoring the initial polynomial is harmless. The supremum on the exceptional event is at most $\exp(C i)$; choose $c_*$ after the moment order. By Jensen on the independent copy this proves (1). All estimates are on the original physical volume, not on a new sequence of periods.

### Grouping with measurable coefficients

There is a stronger version in which one does not sum the last boxes by a single deterministic linear combination. Write $\mathcal P$ for the last partition of the section and $a_*=a_{j_-}$. Then, after decreasing the exponent in (1),
$$
   \left\|\sum_{P\in\mathcal P}
       \left|\sum_{x\in P} c_x(A_x-\mathbb E_\mu A_x)\right|\right\|_p
                                                      \le C_p e^{-\eta i}.
                                                                    \tag{6}
$$
Indeed Jensen for the independent copy applies to this norm as well, and the argument bounded every final box before summing their absolute values. Moreover the maximum of the **normalised** centred sums in the last boxes (the inner sums divided by $a_*^2$) has the bound preceding (6) with any fixed additional polynomial factor absorbed. Thus even separate random multipliers on the last boxes with a polynomial bound on their $p'$-norm, $p'>p$, can be used in (1) by Hölder and summation. Selection changes the individual means by a deterministic term bounded in the same last-box sum by the expectation after selection of the unselected centred sum. Hence both (1) and (6) hold with the new means.

### Application to conditional forces

Use the actual conditional observation of [the score application](YM4_RG_Surface_Sums.md#the-score-application-without-strength-normalisation), with its local centres before any auxiliary resampling of the comparison gauges. Use a bounded polynomial local coefficient in its own gauge at each output with scalar contraction invariant under simultaneous site changes. Let $\mathcal H\subset\mathcal G$ denote the two prior observations. The final noise is independent before conditioning, and a separate multiplier measurable on $(Y,\mathcal H)$ may be used on each last box. Then
$$
 \left\|\sum_{P\in\mathcal P} m_P\sum_{e\in P} c_e\,
        u_e\cdot\nabla_e\log(p_\mathcal G/p_\mathcal H)(Y)\right\|_p
                                                   \le C_p e^{-\eta i}, \tag{7}
$$
where $|c_e|\le i^C a_i^2$, $m_P$ has polynomial $L^{2p}$ bound for $p\ge1$, and we include a full spatial section or polynomially many neighbouring layers. Use (6) with the local scalar $u_e\cdot s_e$, where $s_e$ is the final chord score, and the two projections onto the respective observations. The deterministic means cancel, and the multipliers can be pulled through both projections. For the IV last chord itself truncate the centre only in the local reading of its score at radius $i^3$: the uniform error $i^C e^{-c i^3}$ is summable even with the full count. The argument also allows patchwise choices from a fixed polynomial list of such coefficient rules by taking additional moments first. In (7) the action strengths and any fixed powers of them have been absorbed. There is no assumption of independence between the direction and the final draw at the measured link.

This estimate controls locally prescribed directions multiplied by measurements on the coarser partition. It does not give the same bound with one unrelated globally selected direction for every fine site.
