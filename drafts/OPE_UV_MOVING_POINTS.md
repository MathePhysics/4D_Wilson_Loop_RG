# Moving a polynomial slot in the joint scaling limit

This note gives a proposed extension of [the grid calculation](OPE_UV_MOMENTS.md) to arbitrary point positions at positive scaled distance from the other points and from the contours. It includes a point surrounded by a Wilson contour. Its additional input is the moving-root construction of [P, Section 18](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2432). We need a version of its finite-word estimate in fluctuation units. We prove the required version below. The purely polynomial interpolation proof of [Section 7 of the grid calculation](OPE_UV_MOMENTS.md#7-removing-the-rounding-for-point-fields) is independent of this argument.

Use the notation $a_q,R,p,h,g$ of [equation (4)](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). A polynomial slot has maximum weight $d$. Fix one of its rows $Z^{[d]}_{q,K}(P)$ in that note, where $P$ is homogeneous through $d$. Move the **same microscopic stencil with the same coefficients** to a site tending to $a_q x$. At every step round its root to the next grid, keeping the bounded path to the new root in the support as in P. Denote the final rounded root in grid-$p$ units by $z$ so that $|z-Rx|\leq C$ up to the microscopic rounding error. Let $F$ be its cover single at that grid using the moving controls. Choose the rounding covariantly under translations by grid-$p$ vectors. The true microscopic correlation uses no controls.

## 1. A bound in terms of the unknown terminal readings

For Taylor coefficients $a_l(F)$ in the tree coordinates of the last root, use the norm
$$
 \mathcal B(F)=\sum_{l=0}^{N_*}\|g^l a_l(F)\|_{E_l}
                           +g^{N_*}\|F\|_{\rm lev}\; .
$$
Here $N_*$ is a fixed jet cutoff chosen for the moving estimate at $d$, large enough to contain every reading through $d$. It need not be the cutoff used to choose the original rows. Use the small tree exponent of [P, Section 18.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2482) with the additional reserve of [P, line 1872](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1872). The level norm includes mandatory terms. Let $\mathcal Q_g$ take the Wick coefficients of these scaled jets against $\Sigma_\infty$ and read them on Maxwell directions through $d$, as in [P, line 1895](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1895). Let $\mathcal R_R$ multiply the coordinate of weight $w$ by $R^w$. Define
$$
 \gamma=\mathcal R_R^{-1}\mathcal Q_g F\;,\qquad
 L_F=1+|\gamma|\; .
 \tag{1}
$$
Use a fixed Euclidean norm on the finite real or complex coordinate vector including the constant. The factor $R^{-w}$ compensates for the $R^w$ in the normalisation of the field with that reading.

**Claim.** Uniformly in the rounding path, for sufficiently large $q$ and sufficiently late cutoff at fixed $q$,
$$
 \mathcal B(F)\leq C R^d L_F\; .
 \tag{2}
$$
In the unscaled norm the history at $i$ earlier elementary steps is bounded by
$$
 C R_0^i g^{-N_*}R^d L_F
 \tag{3}
$$
with a fixed $R_0$. The important feature is the absence of any factor depending on the number of earlier blocks except the displayed backward growth.

### The scaled word estimate

Group $k_0$ elementary steps as in [P, lines 2484–2504](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2484) with the last full word ending at $p$. Use the finite adjustments there, applied at the last step with coefficients read at the input of the word. The physical inverse on each ordinary degree costs less than $M^{k_0(d+1/10)}$ and the adjusted operator on the kernel of the physical reading costs less than $M^{-k_0(d+1/2)}$ in that degree at the limiting diagonal. These are the two strict inequalities of the finite word construction. The translation inside a degree can mix different weights and is included in the physical inverse bound.

Consider the last $\lceil A\log p\rceil$ words for a fixed large $A$. Use the same $g$ throughout this window. For the actual incoming strength $x'$ one has $x'g^2=1+O_A(g^2\log p)$ by bounded increments. For one such word $W$ write $T_W$ for the adjusted linear map on singles. In the scaled finite jets $\mathcal J_g$ there is an upper triangular operator by ordinary degree $\mathcal A_W$ such that
$$
 \|\mathcal J_g T_W F_0-\mathcal A_W\mathcal J_g F_0\|
                 \leq C p^{-\epsilon}\mathcal B(F_0)
 \tag{4}
$$
for the auxiliary sections used below, with $\epsilon>0$ independent of the word. Its diagonal is the adjusted moving diagonal just described. Here $F_0$ denotes a single at the beginning of a word, not the original physical stencil.

We detail the changes to [P, Section 13.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1811).

1. Before the last adjustment each elementary leading substitution is the Gaussian expectation of the old polynomial at the shifted stationary linear field plus its centred conditional fluctuation, as in [P, equation (13.1)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1860). A homogeneous degree $l$ produces only degrees at most $l$. In degree $l$ the map is exactly the displaced deterministic substitution $L_l\tau_z$ of [P, line 2440](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2440), using here the elementary offset. Translation and regauging of a Taylor term before contraction change path lengths by at most a fixed constant times one plus the original length. One must compose the translation with the lifted step. Its gain of exponent in [P, line 2450](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2450) pays the tree conversion and the polynomial lengths in the Gaussian contractions. For a scalar output with no surviving leg the initial exponential alone pays them.
2. For the real interpolation in [P, lines 1854–1874](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1854) enlarge the central boxes by the bounded offsets of the finite word. The old and new trees on the comparison quotient still lie in the central quarter for the tuples through radius $C_3\log p$. The exterior tails, the loss for interpolation on the central tuples and the scaled Taylor remainder have the same respective orders as in P. Keep the incoming discrepancy in the second estimate of [P, lines 1819–1824](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1819). For the auxiliary span at any intermediate step the bound below absorbs its cost, even after the polynomial interpolation loss.
3. The last control selected from degree $l$ of the **word input** has numerical coefficient bounded by $C g^{-l}\mathcal B(F_0)$. The finite controls of P have leading vector degree $l-1$. By [P, lines 1864–1866](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1864) the leading chord part gives the required Hessian adjustment in degree $l$, and the scaled divergence is in degree $l-2$ when present. The other terms cost $O(g h^C)\mathcal B(F_0)$ before interpolation. Thus the adjustment contributes its prescribed map on the original degree-$l$ input, with no intervening translation of that numerical functional. All control supports are fixed after $k_0$ is fixed.
4. The unscaled remainder inequality of [P, lines 2497–2499](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2497), multiplied by $g^{N_*}$, costs at most its small full-norm coefficient times $g^{N_*}\|F_0\|_{\rm lev}$ plus a fixed multiple of the scaled jets. Indeed $g^{N_*-l}\leq1$ for every retained grade. This estimate at the intermediate steps, together with the scaled jet bounds there, keeps the intermediate scaled norms bounded by $C_{k_0}\mathcal B(F_0)$. Hence the errors from the finite composition in (4) are still power-small. All the comparison choices are uniform because the offset alphabet and word length are fixed.

**The incoming discrepancy in item 2.** Use the actual auxiliary history from the beginning of the window, starting with one $J_{\rm aux}$ on that grid. Its initial discrepancy is zero because the stencil is a fixed polynomial on the retained links. At the input of the word under consideration its cover mark is $F_0$. The unscaled word estimate of [P, lines 2493–2504](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2493) already applies on this span. Its slope is bounded and the physical inverse costs at most $b_2$ per complete word. At $i$ elementary steps back from the word input the unscaled norm is therefore at most $C C_0^i g^{-N_*}\mathcal B(F_0)$. At the bounded number of intermediate grids within the word use the crude forward bound in terms of $F_0$, including the last control as a linear function of $F_0$. This argument only uses the unscaled contraction.

For each interpolation step take its comparison quotient with output side $N_0\asymp h^2$, and the earlier quotients obtained by enlarging the side by each preceding block ratio. Use identical cover controls on their projections, even at the last step of a word. The bounded extra paths to the moving roots cost a fixed factor per step. The single discrepancy recurrence of [P, lines 799–804](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L799), summed as in [P, lines 1876–1882](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1876), now gives, for the incoming discrepancy at this interpolation step,
$$
 \delta_\Gamma\leq C g^{-N_*}\mathcal B(F_0)
         \sum_{i\geq0} C_1^{i+1}e^{-c M^i N_0}
 \leq C' g^{-N_*}\mathcal B(F_0)e^{-c' h^2}\; .
$$
Here increasing $C_1$ covers intervening incomplete words. In particular $p^{C'}\delta_\Gamma$ costs less than any fixed inverse power of $p$ times $\mathcal B(F_0)$. This proves the discrepancy assertion used in (4) for the auxiliary spans without setting any later discrepancy to zero. It does not presume (2) or (3) for the microscopic field.

Apply [P's section recursion](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1085) to these scaled words. In detail, split each scaled jet into its physical reading and its complement by the fixed right inverse of the reading. In the estimates for the complement first give its norm a common small multiplier so that the bounded physical-to-complement diagonal is small. Take the weights of increasing ordinary degrees successively **larger**, to suppress all strictly upper triangular blocks, including those from complement to physical readings. Add the scaled level norm with a further small multiplier, using item 4. The two strict bounds at the start of the argument leave a contraction and an inverse bound with product strictly below one. The $p^{-\epsilon}$ errors are then absorbed for all large $p$.

### Matching the moving section

Start the window with the translated auxiliary polynomials $J_{\rm aux}$ with the pure leading jets and factors $g^{-l}$ as in [P, line 1889](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1889). Use the construction for the moving jet cutoff. Their span is the same with or without the degree factors. The initial scaled level norm is bounded, and the scaled section is bounded by the preceding recursion. On deleting the small errors in (4) the finite jet recursion preserves upper triangularity of the unit-reading section. The actual scaled jet section differs by $O(p^{-\epsilon'})$ for some $\epsilon'>0$. Indeed the section map is $S\mapsto T_WS(\pi T_WS)^{-1}$ with $\pi$ here applied to the scaled jets. Its difference on two unit sections is bounded by the product of the complementary contraction and the physical inverse, by the equal-reading subtraction of [P, lines 1100–1104](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1100). For comparison of jets alone one uses the triangular leading map with the actual power-small forcing in (4), bounded on the section by the level estimate. Summing the resulting geometric series gives the assertion.

Rewriting in Wick coefficients contracts two or more legs in every nonidentity contribution. Consequently the matrix of $\mathcal Q_g$ on this scaled section is upper triangular with identity diagonal up to the stated small errors on and below the diagonal. The off-diagonal entries are uniformly bounded by the weighted contractions of P. Finite elimination gives a bounded inverse. This proves $\mathcal B\leq C|\mathcal Q_g|$ on the auxiliary end section.

In unscaled variables, start a bounded-slope reference section at the first controlled grid and propagate down the full moving history. The unscaled end section differs from the preceding auxiliary end section at equal ordinary reading by at most $C\theta^{\lceil A\log p\rceil}$ times that reading, with $\theta<1$ the unscaled contraction times inverse in P, Section 18. The auxiliary span starts with bounded unscaled slope as well, by using its unscaled columns. A scaled unit reading costs at most $C g^{-N_*}$ in ordinary units. Take $A$ large enough to absorb this factor. Thus $\mathcal B\leq C|\mathcal Q_g|$ holds also on the full reference section by bounded inversion. No estimate on the growth in $d$ of these constants is used.

For the actual input, (5) of the grid calculation has microscopic norm at most $C(q)b_2^l$ over $l$ controlled words, with $b_2=M^{k_0(d+1/6)}$. This uses [P, line 2508](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2508), the bounded change at each fixed $q$, and absorbs the fixed interval from the old reference end to $p$ into $C(q)$. The unscaled complement at the end is at most $C(q)(a_2 b_2)^l$, with $a_2 b_2<1$, by [P, line 1108](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1108). For each fixed $q$ it can be made arbitrarily small by taking the cutoff late, uniformly in all the offsets. Its scaled jets and Wick readings are bounded by a fixed multiple of its unscaled norm. Decompose $F$ into its reference section and this complement. Then
$$
 \mathcal B(F)\leq C\big(1+|\mathcal Q_g F|\big)
                \leq C'R^d L_F\; .
$$
This proves (2). Apply the backward estimate in the same formula of P with the resulting end bound and the small terminal error. The finitely many intermediate steps of a word only change the constants. This proves (3).

## 2. Reading the coefficients without a Wilson spectator

First divide the actual moving slot by $L_F$. This is a positive numerical factor depending on the cutoff and rounding path. In the joint calculation its scaled terminal norm is now at most $C R^d$ and its history satisfies (3) without $L_F$. The flat expansion of [Section 2 of the grid calculation](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop) then gives the free label $\gamma/L_F$ at $z/R$, up to $o(1)$ in the moments. Indeed through weight $d$ the reading of weight $w$ before applying the edge powers is $R^w\gamma_w/L_F$. Above $d$ the bound $C R^d$ on the coefficients leaves at least one inverse power of $R$ after applying the edge powers. This works for a bounded vector of readings of mixed weights. In the terminal Gaussian error and gradient estimates the extra factors $R^d$ are fixed powers of $h$ already allowed there. The centres are retained at the stop, and the bounded root paths at earlier steps enter precisely the normalised estimates (3) and [P, Section 18.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2506).

It remains to identify the bounded vector of readings. Translate the geometry by whole grid-$p$ steps so that the terminal root is exactly $R e_0$ in grid units. The microscopic point tends in scaling units to a point $x_q$ within $C/R$ of $e_0$. The cover calculation and hence the readings are unchanged. Test with the reflected **aligned** rows $Z_q^{[d]}(P_i)$ at the reflection of $e_0$ for a full basis through $d$. Let $G_{\rm f}$ be their free Gram matrix at distance one from the mirror, and $e_P$ the coordinate column for $P$.

There are two evaluations of this same vector of two-point measurements, using the same cutoff coefficients. The scaled calculation just proved gives
$$
 G_{\rm f}\frac{\gamma}{L_F}+o(1)\; .
 \tag{5}
$$
Replacing $z/R$ by the actual position incurs a vanishing error on these separated free kernels. On the other hand the undivided measurements tend to $G_{\rm f}e_P$ by the pure point interpolation in [Section 7](OPE_UV_MOMENTS.md#7-removing-the-rounding-for-point-fields). That argument uses only aligned grid data and no moving estimate. Alternatively the two-point interpolation alone follows by factoring a fixed fraction of the positive time margin out of each vector. At a smaller native scaled time the norm is bounded by the aligned reflected limit. The intervening translation has first derivatives in scaling units bounded by the spectral estimate $\sup_{E\geq0}a_q E e^{-c a_q E}<\infty$ and the forward cone. This gives an $O(1/R)$ change from the grid location. Division by $L_F\geq1$ gives $G_{\rm f}e_P/L_F+o(1)$.

These comparisons can be made along any accumulation sequence of the bounded vectors $(\gamma/L_F,1/L_F)$ at fixed $q$, keeping the physical matrices chosen in [the grid calculation](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). The separated continuum limits at fixed $q$ apply to positions approached by arbitrary microscopic sequences. If the translation by grid steps varies at fixed $q$ and on a bounded window, pass to a subsequence on which it is constant. The comparison is uniform in the successive upper limits, by the same subsequence argument for a putative violating sequence. In particular it does not require separate limits of the moving controls.

The free Gram matrix is invertible by [P, line 1923](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1923). Subtracting the two evaluations yields
$$
 \frac{|\gamma-e_P|}{1+|\gamma|}=o(1)\; .
 \tag{6}
$$
For sufficiently small error this first bounds $|\gamma|$ by $2|e_P|+1$, and then gives $\gamma=e_P+o(1)$. Thus both the scale and the orientation of the moving reading are fixed. This test uses no Wilson contour.

## 3. Restoring the whole pattern

Use this argument on each moving point separately. The number of distinct labels and their weight bounds are fixed, so (2)–(3) with $L_F$ now bounded give the common terminal units and fixed backward factors needed in [Sections 4–5 of the joint calculation](OPE_UV_MOMENTS.md#4-joint-estimates-before-the-last-integration). Earlier point centres are rounded independently. Their added paths have bounded length in the new grid and the lower bounds on separations can be decreased by a fixed factor. Every transported copy in the array uses the corresponding translated or reflected controls. The cell average uses translations by grid-$p$ vectors, preserving each earlier offset and the numerical coefficients. The microscopic stencil at the original location has not been changed.

At the final flat calculation use the bounded vector $\gamma$ at each rounded root. By (6) it tends to the prescribed homogeneous vector. All the cross kernels of the rescaled separated configuration are continuous under the $O(1/R)$ changes of the point locations. This proves the same joint Wick rule for arbitrary point placements on the compact separated windows. No contour was cut, deformed or analytically translated. There is still no uniform assertion as a point approaches the curve in scaling units.

The new part of this argument is the scaled estimate (4) with the control selected at the beginning of a moving word. A proof relying only on the unscaled end bound at P's fixed physical calibration would lose a power of $1/a_q$ in the array, and would not prove this conclusion.
