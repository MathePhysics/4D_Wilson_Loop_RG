# Using intersecting Wilson loop insertions on the right of the OPE

The question here is stronger than allowing a self-intersection in the shrinking **input**. Can one replace the ordinary local fields in the expansion by a linear combination of genuine self-intersecting Wilson words? The argument below uses a second length and one conventional normalisation at the intersection. It depends on [the proposed open graph estimates](OPE_CROSSING_RG.md). In particular the conclusion is provisional.

## 1. A small second lobe

Take a simple native coordinate polygon $A$ with a specified corner $v$ and character $\operatorname{tr}_\pi$, the normalised trace in an irreducible unitary representation. Use the native simple contours in [P, Theorem 20.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2631) for the application. Keep $A$ fixed for now. At a finer retained grid of mesh $h_p$ place a square $B_p$ of side $2h_p$ at $v$, along the opposite rays to those of the two segments of $A$ there. For sufficiently large $p$, $A$ and $B_p$ meet just at $v$. Orient $B_p$ so that traversing $B_p$ followed by $A$ goes straight through the crossing on both visits. There is no common edge or immediate backtracking. Both loops carry $\pi$.

At the bare level take either of the two rules
$$
 \ell_{\rm join}(A,B)=\operatorname{tr}_\pi(BA)\;,\qquad
 \ell_{\rm sep}(A,B)=\operatorname{tr}_\pi(B)\operatorname{tr}_\pi(A)\;.
$$
We use these as **labels** of the vertex-renormalised graph. For a general representation the counterterms are allowed to use the whole invariant tensor space, not just the span of these labels. Both bare labels evaluate to one on the flat configuration. We keep $v$ as an open vertex and leave all other corners ordinary. The choice of eight terminal slots on $B_p$ is fixed before the block $M$ is taken large. Throughout we take $p$ on the common progression and make the straight estimates with room for the finite modification described below.

Fix a stop $f$ sufficiently fine for $A$ and coarser than $p$. Let $L_{A,K}^f$ be the simple insertion with the cover scalar multipliers through $f$. It differs from the mean-divided insertion of P by a numerical scalar. The target is a graph insertion $J_{p,K}^{f,\ell}$ with
$$
 \lim_{p\to\infty}\limsup_{K\to\infty}
       \mathfrak n_{K,T,b}(J_{p,K}^{f,\ell}-L_{A,K}^f)=0\;.
 \tag{1}
$$
Here $b$ is fixed, the diameter of $A$ is sufficiently small compared with $b$, the cell has a fixed interior margin, and the bound is to be uniform on the larger periods of P. The order of the two limits is essential. In particular $B_p$ has fixed positive physical size while $K$ goes to infinity.

## 2. Why the second lobe must be selected with an interval of the first

Run the [graph construction](OPE_CROSSING_RG.md#5-returning-to-a-common-physical-insertion) down to $p$ with the scalar and matrix factors of the cover. We still have the open polynomial on the intervals of both lobes. Simply taking the full coefficient of $B_p$ would change even the term with no primary intervals selected. There is no pointwise lower bound for this new scalar term on all failure sets. We instead choose the first interval $i$ of $A$ leaving $v$ and make one new slot out of
$$
 G_i=\{i\}\cup\{\text{all eight slots of }B_p\}\;.
$$
Keep each other slot of $A$ as a singleton. For a selection missing $i$, retain no slot of $B_p$. For one containing $i$, select all of $B_p$ and $i$ together. At their joint ends the two possible rules on a simple tensor of runs give, with $H_i$ the transport along $i$ and $H_B$ the ordered lobe transport,
$$
 H_i\longmapsto H_B H_i\quad\text{or}\quad
 H_i\longmapsto \operatorname{tr}_\pi(H_B)H_i\;.
 \tag{2}
$$
Extend by multilinearity, performing the other ordinary joins if the selection also contains the incoming end of $A$. Equation (2) is the use of the final label $\ell$. The vertex matrix has already acted on the open coefficients. One must not apply it again. The new selected run transforms as an ordinary transport with the old endpoints, since $H_B$ transforms by conjugation at $v$.

The empty selection now agrees with the original unmarked density. The connected coefficient on a new interval set is the partition sum in [Lemma 2.3 of the OPE paper](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L285) with $G_i$ as its only nonsingleton group. To check the identity when runs have ends outside the group, first expand each tensor in elementary run matrices. Each term in the full exponential joins in the prescribed order. All occurrences needed to perform (2) belong to the component containing $G_i$. Joins at other ends are precisely those of the remaining primary word. Regrouping by components proves the formula even when the old logarithm carries a connection to the last interval of $A$. The formula commutes with failure coefficient extraction. No division has been introduced at the selection.

After this step use the ordinary open iteration of I on $A$ with its new incoming list. At each subsequent step compute the scalar one-bin and adjacent-pair factors from this list on the cover, with ordinary adjacency restored at $v$. Include those factors down to $f$. This defines $J_{p,K}^{f,\ell}$. It is a numerical scalar multiple of the graph insertion stopped at $p$. The scalar is defined separately for the two labels. It need not be uniformly bounded as $p\to\infty$.

## 3. Entry into the simple-loop estimates

Write each old pure interval coefficient as its bare singleton plus its top singleton correction $s$ plus the remaining small levels $w_i$ of [I, lines 3371–3392](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3371). Denote the weighted size of the latter by $W$. Here and in the next estimates fix the size of $B_p$ in units $h_p$. The number of intervals of $A$ at $p$ can grow.

With no occurrence of the small levels, the grouped polynomial is the ordinary product of the old singleton fillings, with (2) on just the modified interval. Thus the only change on the primary path is a singleton. Its difference from the bare primary transport is zero at the trivial field. To see the termwise top bound, expand the product into the bare detour minus the bare primary word and terms containing at least one top singleton correction. Each of the latter is zero at identity by its preparation. Each term has zero auxiliary derivative there, and the directional derivative on a gradient vanishes by covariance and the zero value. The same holds for the bare difference. Supports are joined through the nine prescribed intervals. The top norm of the modified correction is bounded by
$$
 B'_s=C_*(1+B_s)^9\;.
 \tag{3}
$$
The constant absorbs the finitely many bare factors and the linear and quadratic product bounds. It is independent of $M$ since the top radii and exponents are fixed and the detour has eight unit intervals. It would be incorrect to call this change small in the lowest norm merely because the physical square is small.

Terms involving a small level cost at most $C_M W$ at the bottom rate. Indeed a connected new coefficient containing the distinguished slot has at most nine factors in the partition formula. Every old block in a contributing partition meets $G_i$ unless the whole output is an unchanged singleton group. A block disjoint from $G_i$ consists entirely of untouched labels and would be a separate component. Thus the sums are rooted at a fixed finite set even if the selected subset of $A$ is long. Summing at one of its other selected intervals costs no more than this full sum. The support multiplier for attaching the fixed detour and the change to $M^{2h(D)}$ are bounded at fixed $M$. On nonempty failure sets the disjoint prices multiply exactly. Terms missing the distinguished slot are the unchanged restriction. Put the changed small terms at the bottom level. Their ordinary sum on passing fields has the required covariance and auxiliary independence by the selection identity and the covariance of the singleton part. On failed fields use the full extracted polynomial.

First choose $B_s$ for the graph calculation and a second singleton bound larger than (3) and the singleton bound for $A$. Then choose the common $M$ for these two fixed balls. The estimate $C_2+C_3 B'_s/M$ of [I, lines 3310–3314](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3310) applies also to the distinguished incoming singleton. Its support can leave the edge, but is connected at its owner and obeys the three top identities. In filling a bin it is treated as one correction to the bare primary word. Finally take the folding radius and minimum strength so that $C_M W$ is inside the simple-loop ball. This uses the arbitrarily small residual after (4) of [the graph iteration](OPE_CROSSING_RG.md#4-the-derivative-the-two-changes-and-iteration). Both calculations use the same scalar history. The bound applies for $f$ sufficiently fine and then all $p\ge f$ on the progression with the indicated geometry.

Consequently, on the cover, comparing the grouped list with the ordinary primary history at the same grid $p$ gives, for $f\le j\le p$,
$$
 d_j\le C_M\theta^{(p-j)/n}\;,\qquad 0<\theta<1\;.
 \tag{4}
$$
Here $d$ is the contraction distance of I. At $p$ the distance need only be bounded. Every fixed group of subsequent factors near $f$ has differences tending to zero by the Lipschitz estimate for the divisors. Importantly, (4) concerns the two *normalised open lists*. Multiplying near-one bounds on all earlier factors would give no such result.

## 4. Cutoff removal and the signed test

At fixed $p$ there are finitely many further steps down to $f$. The scalar multipliers of the grouped input have cutoff limits. Here are details of the order of comparisons. On a fixed quotient use its own graph factors up to $p$ and its own ordinary factors subsequently. Replace the fine graph history by a bare restart $r$ steps earlier. At $p$ its error in the finite selection is $O_{p,\Lambda}(\theta^r)$ by (5) of the graph iteration. The bounded polynomial (2) and continuity of the subsequent finitely many inversions preserve this estimate with an enlarged fixed constant. At fixed $r$ the full selections at identity are conditional moments at fixed retained grids with a positive scalar body. This proves convergence by the fixed-grid limit of P. The cover factors for the same finitely many steps are obtained on enlarging the auxiliary period. The reduced comparison of (6) in the graph iteration applies up to $p$, and the bounded selection and the fixed finite product preserve the limit. Thus the multiplier after $p$ is a finite scalar with a nonzero limit at each fixed $p$. The underlying cover-normalised graph at $p$ already has a fixed-geometry limit by [Section 5 of the graph iteration](OPE_CROSSING_RG.md#5-returning-to-a-common-physical-insertion).

To prove (1), shorten the reflected array to side $2b$, so there are sixteen copies of $A$ with positive margins. Compute each of the finitely many choices of graph or simple loop in the different cells. All cells use their own **isolated cover** factors. On the quotient retain the corresponding weak discrepancy, including the entries between copies. At an intermediate grid $j=f+nr\le p$ this discrepancy is bounded by
$$
 C e^{-c b/h_j}
 \tag{5}
$$
uniformly in $p$. Indeed each copy uses the single-diagram comparison with the diameter divided by the period bounded away from one, and the inter-copy terms have the distance to a different cell. For the application below we take $\operatorname{diam}(A)\ll b$. The slot count of $A$ above $j$ is irrelevant to incidence. At $p$ the selection costs a fixed factor by Section 3. Propagating it to $j$ uses the series $\sum_{t\ge0}C_0^{t+1}e^{-cM^t b/h_j}$ of [the OPE comparison](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L332). Choose $f$ sufficiently fine for $b/h_f$ and the geometric margins.

By (4) and (5), the difference of the marked lists at $j$ from those of the array of simple loops costs at most
$$
 C\theta^{(p-j)/n}+C e^{-c b/h_j}
$$
in a common weaker norm. The passage from the cover sum to an incidence sum on a quotient uses a spare support exponent and the bounded multiplicity of projected owners. We cannot conclude by taking just $p\to\infty$ at fixed $j$ because the second term remains.

For the last $r$ steps use the ordinary primary choices of changes on **both** lists. This is exact on extracted selections by the fixed-assignment identity [OPE (2.15)](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L349). Use the primary numerical factors as well. The ratio to the original final factors tends to one as $p\to\infty$ at fixed $j$ by (4), since the number of factors below $j$ is finite. It suffices to compare the final values with these common factors. At $f$ the perturbation is now bounded by $C_0^r$ times its weak size at $j$, by the raw and fixed-factor bounds of OPE Sections 2.4–2.5. This is a difference on the same quotient, so no new image term is added. The estimates apply inside the weak ball. For the second term $C_0^r e^{-cM^r b/h_f}$ is small uniformly in $r$ once $b/h_f$ is large. For the first term first fix $r$ and then take $p$ large. The fixed terminal counts and scalar mass convert this to a bound on the expectation. Thus for any array choice the difference from the all-simple expectation has upper limit at most
$$
 C_{b,f} C_0^r e^{-cM^r b/h_f}
$$
as $K\to\infty$ followed by $p\to\infty$. Let $r\to\infty$. In the signed sum of the sixteen differences the all-simple expectation cancels. The sixteenth root and the pressure multiplier at fixed width preserve convergence to zero. This proves the proposed replacement (1) for cells with the stated large relative margins. The same proof works for any fixed number of such disjoint placements.

## 5. Reconstructing all labels and then the OPE

There are two distinct accuracies in the use of (1). First approximate an ordinary polynomial by simple contours. Only afterwards choose the second lobes small enough for the **actual coefficients of those contours**. Convergence of a single decorated contour without this last choice would be insufficient.

For a fixed small primary contour $A$ at the probe scale, convert $L_{A,K}^f$ to the mean division of P. At fixed $A$ and $f$ the multiplier $c_{A,K}=1/\E_{K,T_0}L_{A,K}^f$ tends to a finite nonzero number $c_A$ by the fixed-stop convergence and [P, lines 3207–3216](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3207). If $f$ is finer than the original terminal subdivision, the change uses a finite number of invertible scalar factors. This statement only concerns primary contours sufficiently small for P's nonvanishing assertion. We can use $c_A$ for both sides of (1) after taking the cutoff upper limit. The error from replacing $c_{A,K}$ by $c_A$ tends to zero at fixed geometry. For real and imaginary parts or an alternating sum with a common reference division, expand into the actual finite list of simple alternatives with their own numerical coefficients.

Let $\rho$ denote the diameter parameter of the **input**. Fix a truncation $D$ and an integer $N>D+1$. For each $\rho$ choose a compatible width $b(\rho)\asymp\rho^{1/2}$ with the centre in its interior. At fixed $\rho$ this is a positive width. By [P, lines 3388–3397](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3388) choose a sufficiently fine primary probe level so that every field $\Phi_a$, $d_a\le D$, has a finite simple-loop approximation in that cell. Choose their individual errors below
$$
 \frac{\rho^N}{2(1+\sum_{d_a\le D}|C_X^a(\rho)|)}\;.
$$
The primary diameters can at the same time be made smaller than any prescribed small multiple of $\rho$. We use exact native centres or P's approximation by native sites. The bound is on the cutoff cell quantity in upper limit, uniformly on the larger periods. At this stage everything is fixed except the secondary resolution.

Write the resulting approximation of the finite sum $\sum_{d_a\le D}C_X^a\Phi_a$ as
$$
 c_0\,1+\sum_{\alpha=1}^L c_\alpha L_{A_\alpha} ^{f_\alpha}\;.
$$
The coefficients here include all primary changes of division. For each $A_\alpha$ use a corner and (2). Now take one common $p$ so fine that the error for **each** of these $L$ terms in (1), without its scalar coefficient, is below
$$
 \frac{\rho^N}{2(1+\sum_{\alpha=1}^L |c_\alpha|)}\;.
$$
This choice is possible no matter how large the finite coefficients are. It uses the common cell and the uniform large-period bound. The new sum is
$$
 \mathcal J^\ell_{D,\rho}
   =c_0\,1+\sum_{\alpha=1}^L c_\alpha
      J_{p}^{f_\alpha,\ell}(A_\alpha,B_{\alpha,p})\;.
 \tag{6}
$$
The number of alternatives is bounded in terms of the finite polynomial choices at $D$. The coefficients and resolutions can be chosen without knowing the final list of fixed exterior point fields. There is no product of different alternatives at one site. The two approximation errors have sum at most $\rho^N$ by the triangle inequality and the choice of resolutions.

Combining this estimate with the polynomial OPE at a **fixed** positive observation margin gives
$$
 \left|S\left((X_\rho-\mathcal J^\ell_{D,\rho})Y\right)\right|
       \le C_{X,Y,D,\epsilon}\rho^{D+1-\sigma-\epsilon}\;.
 \tag{7}
$$
Indeed the ordinary OPE remainder is used at the fixed margin. The separate change of the finite sum is first estimated at $b(\rho)$, then put inside a fixed cell by [P, lines 1354–1365](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1354). There is no loss of $\rho^{-(D+1)/2}$ in (7). The mixed chessboard inequality suffices for fixed exterior point spectators. It also suffices for spectator contours in separate fixed cells. With the same argument each label by itself is the limit of a finite combination of the identity and the new graph insertions. For several separated labels telescope on fixed cells, bounding each already replaced combination by its target and its own cell error.

This argument permits either the joined or the separate label throughout (6). It requires the original detecting representation and geometric choices of [P, Theorem 20.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2631). The choice of $p$ can depend very strongly on the probe levels. It gives no estimate with a fixed ratio of the two lobe sizes, no claim about a single universal figure eight and no scalar renormalisation theorem for the bare trace of a self-crossing word. In particular at finite cutoff a joined **renormalised** insertion generally includes other colour contractions as numerical counterterms.

## 6. Checks still warranted

The reductions (1) to (7) are conditional on the common open graph estimates in [the other note](OPE_CROSSING_RG.md) and the assertion that the regrouped array belongs to the simple-loop iteration as quantified in Section 3. The first checks for an independent reading are the identity and chart bounds of the distinguished singleton on the full reflected array, the small norm of the residual when returning it to level zero, and the common-choice comparison in Section 4. The argument is restricted to a second lobe with a bounded terminal number of edges. Trying to treat a lobe of fixed macroscopic size as one correction in (3) would lose the uniform top bound.
