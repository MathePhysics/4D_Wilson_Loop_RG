# A coefficient estimate from the mean absolute size of one retained observation

A power cost arising in the Haar approximation of a measurable observation was an obstacle to using the individual weight estimates of [the analytic probe calculation](OPE_RG_PROBE_RATE.md). Here we remove that cost from the **physical coefficients**. The first comparison is made with a much closer reflection plane. The second comparison uses the ordinary filtration at a fixed physical distance. In the first comparison we use bounded retained probes, since an upper bound on the mean of a function does not give an upper bound on its reflected square.

We assume the scalar and polynomial construction of P, including the scaled basis and two-point estimate of [P, lines 1885–1934](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1885). We use the [high-accuracy matching](OPE_RG_RETAINED_ACCURACY.md) and the fixed-weight refinement in [Section 5 of the fusion note](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d). No assumption on an infinite set of weights is used.

## 1. Result

Write $s_j=L^{-j}$ and $M=L^{m_0}$. Let $F$ be a gauge invariant measurable function of links in a fixed radius-$r$ box of the retained grid $j$, with
$$
                              \mathbb E|F|\leq1\; .
$$
The mean is in the actual retained law on the given working torus. The function may change with $j,K,T$, including normalisation by the probability of a rare event. Let $\widehat F$ denote its conditional mean given the original microscopic links. Use positions on grid $b$, where $b=3\log_L j+O(1)$ is rounded on the common progression. All positions are in a fixed positive reflection margin.

For fixed $P>0$ and $0<\delta<1$ we can take a finite fitting weight $D$ such that the following assertions hold. The fitted microscopic column $R_D(F)$ is a combination of the ordinary nested basis of P through $D$ at the same point. For every fixed $\varepsilon>0$ the coefficient of the identity and the coefficients $c_A(F)$ of positive weights satisfy respectively
$$
 \begin{aligned}
    |c_1(F)|&\leq C\;,\\
    |c_A(F)|&\leq C_{D,\delta,\varepsilon,r}
                  L^{-((1-\delta)d_A-\varepsilon)j}
                         \; .
 \end{aligned}
 \tag{1}
$$
The label $1$ denotes the identity. The single-slot error at the fixed margin is $O(L^{-Pj})$ in reflection norm. The same fits can be used in a product of a fixed number of such slots at mutual distances at least $c/j$ within a shrinking region, with product error $O(L^{-Pj})$ after choosing $D$ for that number of slots. All statements use the original cutoff limit first, then the specified volume limit, at each fixed $j$. We give the simultaneous argument in [the joint estimate](OPE_RG_REAL_PATCHES.md).

The constants may depend on $\delta$. In particular we cannot substitute a decreasing $\delta(j)$ into (1) without an additional estimate.

## 2. One fit and two distances

Choose any large fixed Haar accuracy exponent $A_0$. By [the conditional density calculation](OPE_RG_FIXED_PATCH.md#2-eliminating-arbitrary-dependence-on-the-local-links) the Haar projection $F^\circ$ through degree $O_{A_0,r}(j)$ satisfies
$$
 \|\widehat F-\widehat {F^\circ}\|_\infty\leq C L^{-A_0 j}\;,\qquad
 \|F^\circ\|_{\rm in}\leq U=C L^{B j}\; .
 \tag{2}
$$
Here $B=B(A_0,r)$ is fixed before choosing $D$. For the first bound condition first on the field and seeds just before the last chord. The bound already holds on this conditioning and hence on taking the pullback. In particular $\mathbb E|\widehat {F^\circ}|\leq 1+C L^{-A_0 j}$. There is no analogous claim here about the mean absolute value of the polynomial $F^\circ$ itself.

Fit $F^\circ$ by the propagated microscopic section of weight $D$ with its reading matched at $b$, as in [the proof of the two-probe estimate](OPE_RG_PROBE_RATE.md#3-upper-bound-from-the-two-independent-fits). In the isolated cover history let $J$ be an intermediate compatible index with $b\leq J\leq j$. The difference of the two rows there satisfies
$$
 \|e(J)\|_{\rm lev}\leq C_D U
               L^{-(D+1/4)(j-J)}\; .
 \tag{3}
$$
Indeed the transverse estimate is immediate from [P, lines 1100–1109](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1100). For the physical difference solve backwards from zero at $b$. Its bound is the same up to the fixed factor $C_D b_1/(1-a_1 b_1)$, with $a_1=M^{-D-1/4}$ and $b_1=M^{D+1/8}$. At $j$ this bounds the fit itself by $C_D U$. At finer grids the microscopic fit has the usual geometric allowance by the backward estimate on its own section.

Take $q$ compatible with $q=(1-\delta)j+O(1)$ and write $h=\log q$. Fix an integer $R$ which is twice a power of $L$ and satisfies $R\asymp h^4$. Test the **same** microscopic difference with the mirror at distance $R s_q/2$ from its centre. The centre and its reflected copy lie on the $q$ grid. In the common centred coordinates one can start the reflected calculation with the actual two stencils and stop the controls at $q$. The fitting equations which determined their numerical coefficients were solved further down at $b$. There is no use of corrections through $b$ in this short-distance expectation. The earlier corrections miss each other's differentiated links, including the backward enlargement of the retained slot, by $R\to\infty$ and $j-q\asymp j$. At each earlier grid the separation in cells increases geometrically. For a translated placement use the same cover prescription translated by a $q$-grid vector, which is allowed because its centre is on the $b$ grid.

More explicitly, take units $t=C_D U L^{-(D+1/4)(j-q)}$ at $q$ and $C R_0^d t$ at $d$ ordinary steps above $q$, with $R_0$ larger than $a_1^{-1},b_1$. At $j$ both individual alternatives fit. Period discrepancies and mixed terms inherited at $j$ pay the distance $cR L^{j-q}$ in those units, so that even a change of units by $e^{C_D j}$ is harmless. From $j$ to $q$ the recurrence of [P, lines 797–812](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L797) applies in the difference units by (3). At $q$ the number of cells on a shortened torus of side comparable to $R s_q$ is $O(R^4)$. The array and pressure estimate given in Section 3 below shows
$$
 \big\|[\widehat {F^\circ}]-[R_D(F)]\big\|_{\rm short}
                 \leq C_D q^{C_D} L^{B j-(D+1/4)(j-q)}\; .
 \tag{4}
$$
Take $D$ large enough that $\delta(D+1/4)>B+P+2$. The right hand side tends to zero. We use this only on $F^\circ$. We shall test its pullback by quantities with polynomial supremum growth in $q$. The original loss $L^{B j}$ has been absorbed without bounding the fitted microscopic coefficients by powers of the inverse **short** margin.

## 3. The small reflected array

We record the precise version of the cell argument used twice here. At grid $q$, suppose a single or a signed difference with available end unit $t$ has the previous separated estimates of P at a margin $R s_q/2$. The requirement on earlier mixed and single discrepancies is the normalised one of [P, lines 797–813](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L797), with the inherited terms included at the corresponding joins. The same bound applies to the actual reflected conjugate.

Use a cell of side $d$ a fixed power of $L$ below $R s_q/4$, comparable to $R s_q$. Choose its shifts so the two centres lie in separate cells at relative offsets on the $q$ grid with a fixed fraction of the width as margin. One may instead first use the individual subcell bound [of P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1354). Any pullback used in the cell must have dependence radius $o(d)$. In the estimate for (4) this follows from $j-q\asymp j$. In Section 4 the new grid will be above $q$ by a sufficiently large multiple of $\log q$ ordinary steps. Every aligned copy of the same test is supported in its own cell. The dependence regions therefore agree with the simultaneous retained choices by conditional independence. All numerical coefficients including any Haar approximations from the original period are kept unchanged on shortening.

Shorten the fully reflected array to side $2d$ and use the sixteen-copy estimate. If necessary, take $d$ one fixed factor smaller and realign the centres. The pressure cost has logarithm $O(1+\log q)$ by [P, lines 281–284](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L281) and the geometric sum of the one-ratio comparisons in [P, line 1326](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1326). Here the last side in $q$ units is comparable to $(\log q)^4$, larger than the additional refinement required for the short-period comparison. The pressure factor thus costs a fixed power of $q$. At the last integration $V=O((\log q)^{16})$ sites suffice. After taking out the end units, the absolute sum of the finitely many marked partitions on passing data costs a constant times the **actual positive unmarked density**. For failed data the absolute majorant gives $\exp(CV-cX_q)$, since at least one failure price is present. The lower mass after removal of the extensive constant is at least $\exp(-CV(1+\log X_q))$ by integrating a product of balls of radius $c X_q^{-1/2}$ as in [P, lines 1335–1339](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1335). Thus the divided contribution from failures is bounded, by the strength bound of P. Taking the root and using the mixed inequality for the original two cells gives
$$
                        \|[\text{test}]\|_{\rm short}
                                   \leq C q^{C_{\rm pr}} t\; .
 \tag{5}
$$
The power from the pressure here is independent of how many additional steps **above** $q$ are later used to construct the test. No positivity of a separate term of a marked logarithm is needed.

## 4. A bounded dual family near the probe

Use the microscopic basis $\Psi_\alpha$ of [P, lines 1885–1899](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1885) on the **same physical span through $D$** as the fit, with the factors $R^{w_\alpha}$ of [P, lines 1927–1934](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1927). Include the constant. By that two-point estimate and [the rank argument](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1994), the short Gram matrix is bounded above and has a least eigenvalue bounded away from zero in the successive limits. Use the exact two sites just chosen. At grid $q$ the cover rows of these columns have unscaled norms at most $C q^{C_0}$ by the $g^{-N_*}$ allowance and the finite number of powers of $R$. Their earlier history has a fixed geometric allowance per step by the inverse on the section, including the initial transient.

We need the following additional assertion. For every fixed accuracy exponent $H>0$ one can replace these columns at this short margin by retained polynomials $Y_\alpha$ with
$$
 \|\widehat Y_\alpha-\Psi_\alpha\|_{\rm short}\leq C_H q^{-H}\;,\qquad
                 \|Y_\alpha\|_\infty\leq C_H q^{C_H}\; .
 \tag{6}
$$
To prove this take $u=q+m_0 k$ with $k=\lceil A\log q\rceil$ ordinary steps, using $A$ large but fixed. At $u$ use the section $J_{\rm aux}$ of [P, line 1165](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1165) and the same weight and controls as for the microscopic family through $D$. Match readings at $q$. For a target of norm at most $Cq^{C_0}$ at $q$ the necessary coefficients at $u$ cost $Cq^{C_0} b_1^k$. The real supremum of the section on its fixed compact stencil is bounded, proving the second inequality. At $q$ the difference costs $C q^{C_0}\theta^k$ with $\theta=a_1 b_1<1$. At depth $d$ above $q$ the units $C R_0^d q^{C_0}\theta^k$ suffice by [P, lines 1100–1111](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1100) with $R_0\geq b_1/\theta$ enlarged for the earlier slope allowance. The inherited multiple terms at $u$ pay distance $c R M^k$, which absorbs all the geometric costs at that join. The dependence radius of $Y_\alpha$ is $O_M(s_u(1+\log u)^2)=o(R s_q)$. All latest-noise integrations therefore have the required disjointness. Apply (5) with $t=C q^{C_0}\theta^k$. Taking $A$ so that $C_0+C_{\rm pr}+A\log\theta<-H$ proves the first inequality. The constants $C_0,C_{\rm pr}$ are chosen before $A$.

By (6) the mixed matrix
$$
                    G_{\alpha\beta}
                  =\langle\widehat Y_\alpha,\Psi_\beta\rangle_{\rm short}
$$
differs from the short Gram matrix by $o(1)$ in a fixed finite dimension. Its inverse is uniformly bounded. This argument bounds the matrix before using any estimate on the coordinates of $R_D(F)$.

Write $R_D(F)=\sum_\beta z_\beta\Psi_\beta$. If the originally specified patch is at a different positive time, translate its whole short test through a retained mesh vector. The mean bound in (2) is preserved since the retained law is invariant under its mesh translations and the time direction is unchanged. Reflection of the opposite pullback preserves its supremum. Hence
$$
 \begin{aligned}
 |(Gz)_\alpha|
  &\leq \|Y_\alpha\|_\infty\,\mathbb E|\widehat {F^\circ}|
      +\|\widehat Y_\alpha\|_{\rm short}
                        \,\|\widehat {F^\circ}-R_D(F)\|_{\rm short}\\
  &\leq C q^{C_1}\; .
 \end{aligned}
 \tag{7}
$$
Only the second term uses reflection Cauchy–Schwarz. The first term uses the true probability and the supremum of the opposite **bounded** test. In particular no $L^2$ or pointwise bound on the original $F$ is needed. Equation (7) and the inverse bound imply $|z|\leq C q^{C_1}$.

This gives two useful consequences. First the physical short norm of $R_D(F)$ is at most polynomial in $q$. Second, the cover norm of the same microscopic combination at $q$ is at most $C q^{C_2}$, because the $\Psi_\beta$ have that bound and the adjusted single update is linear on the common history. In this calculation use the controls of the original through-$D$ column of P up to $q$, as in the construction of those scaling vectors. If the centred calculation has been made in a translated frame, centre the earlier controls in this same frame as well. The column is unaltered at the microscopic level. Crucially the estimate $q^{C_2}$ now replaces the cost $L^{B j}$ at $q$.

## 5. Reading each weight at a fixed margin

Fix a positive weight $w\leq D$. Starting with the microscopic combination $R_D(F)$ just estimated, change the subsequent comparison at grid $q$ to the one through $w-1$. Work at its original location, with the original fixed macroscopic margin. The change of finite ladder norms costs a fixed factor. The same fact can be seen by returning the ordinary rows to the common bottom rate and using the interior jet bounds at each of the new fixed orders. The preceding microscopic history costs at most $C q^{C_2}B_0^d$ at depth $d$ above $q$ by the bound on the $\Psi_\beta$ and their respective backward allowances. It is not restarted from the old Haar bound.

Use $a_1=M^{-w+\varepsilon_0}$ with fixed small $\varepsilon_0>0$ as in [the consecutive fits](OPE_RG_PROBE_RATE.md#6-keeping-the-individual-output-weights). The transverse estimate and the backward sum after matching at a fixed end give an ordinary combination $R_{w-1}'$ with
$$
       \|[R_D(F)-R_{w-1}']\|_*
                       \leq C q^{C_2}L^{-(w-\varepsilon_0)q}\; .
 \tag{8}
$$
For the reflected estimate the earlier rows at $q$ crossing between the two copies have the fixed physical separation in units of $s_q$. It pays for dividing by the new, smaller difference units. Earlier inverse growth is covered by increasing $R_0$ in the difference estimate. All later controls act at separated sites. The fixed-array comparison uses [the uniform period argument](OPE_RG_UNIFORM_PATCHES.md) with identical prescribed coefficients on the two periods. The coefficients in (7) may depend on the original period, but once determined their cover bound and the support estimates used for this array are uniform. There is no need to compare the mean of a rare patch event on two tori.

In the common nested basis $R_{w-1}'$ has no coefficient at weight $w$ or above. The fixed-margin Gram matrix through $D$ has an inverse bounded uniformly in the physical limits, also for the finitely many moving positions at each fixed $j$ in a compact neighbourhood of the centre. Thus (8) bounds every coefficient of $R_D(F)$ at weight $w$. Since $q=(1-\delta)j+O(1)$, choose $\varepsilon_0$ small and absorb the polynomial in $q$ in the remaining slack in (1). The constant coefficient is bounded since $\mathbb E\widehat{F^\circ}$ is bounded, the fit has a vanishing error at the fixed margin and all the other coefficients tend to zero with bounded physical means. The latter assertion about the error follows from (3) at $b$ and crude continuation to a fixed end, at cost $L^{O_D(b)}$, as in [the replacement estimate](OPE_RG_RETAINED_ACCURACY.md#4-simultaneous-differences-on-the-actual-quotient). This proves the single-slot assertions. $\square$

For a prescribed finite set of **low** weights and any loss $\zeta>0$ one may first choose $\delta$ small enough that the rate for these coefficients is $L^{-(w-\zeta)j}$. Then choose $D$ and the thresholds as above. For the higher weights up to that $D$ one still has (1). It would be circular to require $\delta D<\zeta$ when choosing $D$ by the inequality following (4). The estimates below always separate these two uses.
