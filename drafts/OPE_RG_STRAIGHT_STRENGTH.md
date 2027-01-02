# The strength on the common straight grids

We need a linear lower bound on the strength in the prepared quadratic iteration in order to control a marginal power of the retained mesh. The original Wilson flow and the straight retained flow have the same initial coupling but use different steps. Here we identify the coefficient of the linear term on the straight grids by summing the **actual scalar increments** of P and I. We use the pressure bounds of P first, before making any improvement on them.

Let $M=L^{m_0}$ be the fixed straight ratio. Use $X_{K,j}$ for the strength parameter with $g_j=X_{K,j}^{-1/2}$ of the straight construction, so $X$ itself multiplies the classical action. In this note $g^{\rm W}_i$ denotes the separate flow of W. Put $\nu=2c\log L$ with $c$ in [W, lines 989–993](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L989). After the switch, for sufficiently fine common indices,
$$
                   X_{K,j}=\nu j+O_M\big((1+j)^{1-31/256}\big)\; .
 \tag{1}
$$
The constants can depend on the fixed scalar choices and the final coupling. The estimate is uniform over the part of the trajectory from a fixed sufficiently fine common end up to the first grid in the common regime. We exclude the pre-switch and exceptional blocks from the per-step asymptotic used below.

## 1. The increment of the cover coefficient

Take a step from $j+m_0$ to $j$ with both endpoints in the common regime. Its incoming strength is $x=X_{K,j+m_0}$. In the sign convention of [I, lines 3090–3101](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3090) the raw ordinary contribution to the negative action, apart from the classical term and explicit constants, is $T_{\rm raw}P+D+E$. The deterministic shift of the old levels has zero curvature reading. Indeed for a commuting flux on the periodic lattice of side $N$, the constrained old field is the corresponding sample on the lattice of side $MN$, and the drift fixes it by [I, lines 2061–2073](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2061). A factor $M^{-4}$ per old rooted quadratic is cancelled by the $M^4$ old roots in a new cell. The old **summed** reading is zero. Matching tails vanish on every passing repetition and leave it zero.

The deterministic change of chord in P must be kept outside this argument. It is in $E$ by [P, lines 358–366](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L358), including its zero-displacement part. Its norm is bounded by $C_M x e^{-c_M R_j}$ and hence negligible at every fixed power of the inverse index. By [P, lines 380–401](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L380) the remaining ordinary error, with the unmodified saddle and precision, has norm at most $C_M x^{-1/8}$. The curvature extraction is a bounded functional at those rates. One can use the affine flux test on the weak sums or the prepared linear functional on their difference as in [P, line 520](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L520). The coefficient is extracted on the cover. The two quotient errors are not part of it. The straight case has one strength coordinate by the signed permutation symmetry.

It remains to check that the determinant supplies a **single number across the common indices**. Equality for two cutoffs at the same index alone would not justify this. Use the determinant of the forest precision per unit strength, with negative-action sign $+\tfrac12\operatorname{Tr}\log H$. The scalar factors from rescaling the Gaussian and normalising the chord have no curvature reading. The forest is the same on every ordinary block in its own grid units. In those units the regular energy on every fixed passing period is the same limiting regular energy, by [P, line 341](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L341) and [I, lines 2553–2562](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2553). More explicitly, successive regular energies agree in the limit by the summable comparison in microscopic depth on that fixed period. The common centre is then fixed by the regular fibre inequality, and the regular gradients and inverse drift agree by analytic convergence and contraction. The total action, the deterministic projection within the block and the chord time are identical in the regular formula. Differentiating this formula twice at the centre gives the same forest precision. In this check the unmodified drift is used, as prescribed in P. There is no assertion that all rough extensions at indices separated by $m_0$ coincide.

To relate this equality on passing periods to the cover reading, take the commuting flux and zero flux in [I, lines 3155–3161](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3155). On a sufficiently large period both are passing. The sum of the projected log records agrees with the periodic trace up to $C_M N^4e^{-c_M N}$ by the matrix support expansion and lifting of the short records in [I, line 3153](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3153). The difference at flux and zero, in the large-period limit, determines the quadratic coefficient by integer polarisation. Thus the cover determinant reading is independent of the grid index even if the chosen record descriptions or rough extensions vary. Write $\tau_M$ for its increment in action units.

Combining the three parts gives
$$
            X_{K,j}-X_{K,j+m_0}
                  =\tau_M+O_M\big((1+j)^{-31/256}\big)\; .
 \tag{2}
$$
Here we used only the pre-existing lower bound $x\geq (1+j)^{31/32}$ at sufficiently fine grids from [P, lines 496–518](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L496). In particular there is no assumption that the wanted slope is positive in obtaining (2).

## 2. Fixing the sign and normalisation

Choose a sufficiently fine fixed end $f$. The pressure estimate [P, lines 256–260](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L256) bounds $X_{K,f}$ uniformly for late cutoffs. Sum (2) **backwards** from $f$ to get
$$
 X_{K,j}=X_{K,f}-\frac{j-f}{m_0}\tau_M
                        +O_M\big((1+j)^{1-31/256}\big)\; .
 \tag{3}
$$
Even without using W to identify the coefficient, $\tau_M\geq0$ is impossible. A positive value contradicts positivity of the fine strength, and zero contradicts $X_{K,j}\geq (1+j)(\log(2+j))^{-C}$ on arbitrarily long such segments. This proves the linear lower bound needed for the [quadratic calculation](OPE_RG_QUADRATIC_FLOW.md#3-products-on-successive-grids).

For the value, let $j_{\rm sw}$ be the fine end of the common segment. By [I, line 3172](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3172) and the bounded change of switch index in P,
$$
 j_{\rm sw}=K-O_M((1+\log K)^4)\;,\qquad
 X_{K,j_{\rm sw}}=(g_0^{\rm W})^{-2}+O_M((1+\log K)^4)\; .
$$
Indeed the bare inverse square is of order $K$ by [W, lines 95–98](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L95), and the exceptional block and each of the finitely or logarithmically many preceding changes cost a bounded amount by [I, lines 3161–3172](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3161) and [P, lines 336–341](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L336). The number of these steps is bounded by the indicated fourth power. The initial law is exactly that of W.

For completeness the original coupling comparison is the sum in [I, line 986](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L986) with the full length $K$. The errors of the original decrements relative to $b_i$ cost at most $C(\hat g_{i-1}p_0(\hat g_{i-1})+\hat g_i^{\kappa_0-4})$ by [W, lines 1090–1096](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1090). The window bounds their sum by $o(K)$, since at distance $d$ from the coarsest grid the first part is at most $C(1+d)^{-1/2}$ times a fixed logarithmic power, and the second is summable. The [zero-coupling coefficient sum](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1103) is $\nu K+O(1)$. This gives $(g_0^{\rm W})^{-2}/K\to\nu$. Divide (3) at $j_{\rm sw}$ by $K$ to conclude
$$
                            \tau_M=-m_0\nu\; .
$$
In particular it is the **negative** increment in passing to the coarser end, with the factor $m_0$ because one ordinary step contains $m_0$ elementary spacings. Substitution in (3) proves (1). $\square$

## 3. A summable reciprocal error

For common indices $f<q$ in this range, sum the reciprocal estimate from (1) along the progression. The bound $|X_{K,j}^{-1}-(\nu j)^{-1}|\leq C_M j^{-1-31/256}$ and the integral comparison for the harmonic sum give
$$
        \sum_{j=f+m_0,\,f+2m_0,\ldots,q} X_{K,j}^{-1}
             =\frac{1}{m_0\nu}\log(q/f)+O_M(f^{-31/256})\; .
 \tag{4}
$$
In particular the exponential in (4) of [the quadratic row argument](OPE_RG_QUADRATIC_FLOW.md#3-products-on-successive-grids) costs a power of $q/f$ at fixed $M$. This conclusion uses the ordinary **unscaled** step error of order $1/X_i$ there. A bound of order $1/\sqrt{X_i}$ would instead give a cost exponential in $\sqrt q$.
