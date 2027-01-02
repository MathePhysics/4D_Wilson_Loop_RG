# What a missing polynomial component would have to detect

We combine [the actual exterior norm](OPE_RG_EXTERIOR_TEST.md) and [the fixed-patch estimate](OPE_RG_FIXED_PATCH.md). The new point is that the witness can be taken on a retained grid, and conditional smallness holds in essential supremum under the **physical** law. We need no bound on the size of the witness as a polynomial in its own variables.

Fix the signed input $Z_{n,K}$ of [the exterior calculation](OPE_RG_EXTERIOR_TEST.md#1-a-quantitative-estimate-independent-of-the-period) with no subtraction. Let $Z=\mathcal R_a(h_\varphi)$ denote its limiting vector and $\Delta=\|(1-P)Z\|$ its distance to the closed span of ordinary single fields. Here $P$ is the Hilbert projection in the chosen periodic infinite-volume limit. Use a compatible grid $j=j(n)\to\infty$ no finer than the joining grid. It can be arbitrarily slow. Take the original cutoff first, then $n$, then the chosen period sequence. Write $s_j=L^{-j}$.

## 1. An estimate involving only one marked half

Let $S_{j,r}$ be the patch of retained links in a box of fixed radius $r$ grid units about $ae_0$. For fixed $p\geq0$ take the ball of gauge invariant functions $F$ on this patch with $\mathbb E|F|\leq s_j^{-p}$. Define
$$
 d_{r,p}(n,K,T)
    =\inf_F\sup_{\|Y\|_{j,*}\leq1}
       \left|\Lambda_j\big(H_j^+(Z_{n,K})\,\Theta Y\big)
                     -\mathbb E\big(F(V_j)(\Theta Y)(V_j)\big)\right|\; .
 \tag{1}
$$
The exterior tests $Y$ are those of [equation (4)](OPE_RG_EXTERIOR_TEST.md#2-the-exterior-test-at-a-retained-grid). One may use bounded tests and take closure. The patch itself must have its prescribed enlarged support inside the half. This holds at large $n$ for every fixed $r$. The two factors in the last term are separated at the original cutoff. The second expectation is on the same retained law as the one used to form the marked row. Truncation extends the formula from bounded tests $F$ to the stated ball by the conditional density estimate in [the patch proof](OPE_RG_FIXED_PATCH.md#2-eliminating-arbitrary-dependence-on-the-local-links).

Then
$$
 \boxed{\displaystyle
 \Delta=\inf_{r,p}\limsup_{T\to\infty}\limsup_{n\to\infty}
                                 \limsup_{K\to\infty}d_{r,p}(n,K,T)\; .}
 \tag{2}
$$
Indeed (1) is the distance of $\mathsf P_j Z_{n,K}$ to the pulled-back trials $\widehat F$ in the reflection space. The projection $\mathsf P_j$ is onto all admissible retained test vectors at this grid. The trials already belong to this closed space. For every trial the Pythagorean identity gives
$$
 \|Z_{n,K}-\widehat F\|_*^2
   =\|\mathsf P_j Z_{n,K}-\widehat F\|_*^2
                           +\|(1-\mathsf P_j)Z_{n,K}\|_*^2\; .
$$
The last term is independent of $F$ and tends to zero in the specified limits by [the recovery estimate (12)](OPE_RG_EXTERIOR_TEST.md#4-what-happens-to-the-mixed-logarithmic-rows). It is important here that the same test space is used for every trial.

For fixed $r,p$, the [patch proposition](OPE_RG_FIXED_PATCH.md#1-the-assertion) puts each $\widehat F$ within $C_T s_j$ of the ordinary span through some fixed $D$. Thus the lower bound follows by taking the finite Gram limits with the signed column, which exist by [the period lemma](OPE_SIGNED_PERIODS.md). For the upper bound choose a fixed finite ordinary trial in the approximation to $PZ$. Its retained auxiliary version fits a fixed $r,p$ and tends to that trial in reflection norm in the successive limits. This is [P's one-slot comparison](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1411) applied also to its reflection. Now let the finite trial approach $PZ$. This proves (2).

[The fixed-power example](OPE_RG_FIXED_POWER_LIMIT.md) shows that (2) need not be attained at a finite radius and power, even for a signed vector that belongs to the closed ordinary single-field space.

## 2. Conditional invisibility to all powers

A diagonal of $T,n,K$ will be called admissible here if $T$ is in the chosen sequence, all three indices tend to infinity, and the following fixed tests have their prescribed limits along it.

1. Every finite Gram matrix of $Z_{n,K}$ and the first finitely many ordinary basis fields at $ae_0$ tends to the corresponding Gram matrix of $Z$ and those fields. For the signed vector and each fixed basis column the norm lost under $\mathsf P_j$ tends to zero.
2. The auxiliary representative of each fixed basis field has vanishing reflection error against its original column and the fixed power bound on the actual marginal from Section 1.

Such diagonals exist by the order of limits above. Both conditions are countable, using a fixed nested basis. They allow a finite list of further requirements at each diagonal step, provided these hold eventually in the same successive limits.

**Proposition.** The inequality $\Delta>0$ is equivalent to the existence on an admissible diagonal of gauge invariant exterior tests $Y$ with $\|Y\|_{j,*}\leq1$ for which
$$
 \begin{aligned}
 \liminf \left|\Lambda_j\big(H_j^+(Z_{n,K})\,\Theta Y\big)\right|&>0\;,\\
 \left\|\mathbb E\big((\Theta Y)(V_j)\mid V_j|_{S_{j,r}}\big)\right\|_\infty
                               &=o(s_j^p)
 \end{aligned}
 \tag{3}
$$
for every fixed $r,p$. For necessity the first limit can be made equal to $\Delta$. The diagonal and tests may be chosen together. It suffices to use integer $r,p$.

**Proof of necessity.** At diagonal stage $l$ take patch radius $l$ and exponent $\sigma=l+1$ in the patch proposition with mean bound one. Take $D_l$ at least its resulting weight and at least $l$. Increase the weights to be nested. At this stage $D_l$ is fixed before all cutoff and period choices. In the retained test subspace project $\mathsf P_j Z_{n,K}$ off the span of $\mathsf P_j\mathcal V_{D_l,K,T}$. Denote the result by $v$. For each fixed $l$ its norm tends to the distance of $Z$ from the ordinary span through $D_l$. This follows by the finite projected Gram convergence and the limiting independent basis. That distance is at least $\Delta$ and tends to $\Delta$ as $l$ increases.

Choose a sufficiently large $T$, then $n$, then $K$ so the norm is within $1/l$ of that distance and all the required earlier fixed tests are as accurate as $1/l$. Choose $n$ so large that the constant $C_{T,l}$ in (2) of the patch note obeys $C_{T,l}s_j^{l+1}\leq s_j^l$. This is possible at fixed $T,l$. For the unit vector $v/\|v\|$ in the test subspace, orthogonality to the projected ordinary span implies orthogonality to the original span. Hence for every gauge invariant test with mean absolute size at most one in that patch,
$$
               |\langle v/\|v\|,\widehat F\rangle_*|\leq s_j^l\; .
 \tag{4}
$$
In particular the bound is uniform in the choice of its sign and its concentration on a rare set.

To use actual exterior tests, approximate $v/\|v\|$ by pullbacks of bounded tests in reflection norm, with norm at most one. Gauge averaging is permitted since all the original targets are invariant and the kernels are covariant. At the fixed finite parameters all the pullbacks in the unit mean ball above have bounded reflection norm, with a common finite bound by [equations (4)–(5) of the patch note](OPE_RG_FIXED_PATCH.md#2-eliminating-arbitrary-dependence-on-the-local-links), or simply by the uniform upper and lower bounds on the chord density of this patch. Take the approximation accurate enough that (4) costs at most $2s_j^l$ and that the signed pairing changes by at most $1/l$. No estimate on the norm of a right inverse for the pullback is required.

By disjoint backward dependence of the two halves, the pairing in (4) for this test is exactly $\mathbb E(F(V_j)(\Theta Y)(V_j))$. Duality of $L^1$ and $L^\infty$ gives the second bound in (3) with $2s_j^l$ at that stage. Gauge averaging preserves the conditioning marginal and the linear functional, so restricting the tests in (4) to invariant ones does not change the supremum. Smaller patches inherit the bound by conditioning again. Taking this diagonal proves (3). The norm of the residual is the pairing of its own unit vector with the signed input, proving the assertion about the first limit.

**Proof of sufficiency.** Take any fixed ordinary trial and replace it by its retained auxiliary representative. For some fixed $r,p$ its mean absolute size is $O(s_j^{-p})$ in the box $S_{j,r}$. Thus (3) makes its pairing with $Y$ tend to zero. The replacement error vanishes by admissibility and the unit norm bound. The same is true for every finite trial. If their span approximated $Z$, the first line of (3) would contradict Cauchy–Schwarz and the Gram limits along the diagonal. More precisely that lower limit cannot exceed $\Delta$. $\square$

## 3. The remaining implication

[The separated-patch argument](OPE_RG_SEPARATED_PATCHES.md) now extends this invisibility to any fixed number of links in a ball of radius $O(s_j^\alpha)$ with $\alpha>0$. The [two-patch test at inverse logarithmic separation](OPE_RG_LOG_DISTANCE.md) shows that a positive deficit would have to be detected on a pair of patches spaced at order $1/j$. Its Section 3 removes both single-patch responses at those moving positions.

Condition (3) is now a question about the actual conditional laws on a retained grid. It asks whether a nonzero response to the signed column can persist while the exterior test is invisible in every fixed local box to every power. A proof that it cannot persist would settle the ordinary polynomial four-point question, by the [gap criterion](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions). The second line alone says nothing directly about the conditional response given the **union** of two boxes separating in grid units. Those are precisely the data used by a product of two retained approximants at fixed physical separation. Nor does (4) bound the response on boxes of increasing radii uniformly in the power. This is the unresolved inference. Equations (2)–(3) are equivalences, with no presumption that the conditional estimate on such a union holds.
