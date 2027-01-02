# A power bound on the whole signed sum of retained functions

Here the input to the estimate is $\mathbb E|X|$ for the **sum**, measured on a single retained field. No bound on the sum of the absolute costs of a prescribed list of alternatives is assumed. We prove a finite decomposition with a polynomial loss in the number of available positions. We then obtain an ordinary single-field approximation below power eight and compute the actual mean cost of the signed Chebyshev test.

## 1. An estimate for overlapping alternatives

Let $I$ be a finite set of $N$ distinct patch centres, and write $V_i$ for the link variables on the $i$th patch. Let $\mu$ be their true joint law and $\mu_i$ their individual laws. For a subset $S$ write $\mu_S$ for the marginal, and $\pi_S=\bigotimes_{i\in S}\mu_i$. Put $\pi=\pi_I$. Fix $m\geq1$ and assume
$$
       \max_{|S|\leq 2m}
        \left\|\frac{d\mu_S}{d\pi_S}-1\right\|_\infty
                              \leq \epsilon<1/2\; .
 \tag{1}
$$
Only subsets with at most $2m$ members are tested. The density of the full family may be far from a product.

Let $X$ be a finite sum of integrable functions each depending on a set of at most $m$ patches. At fixed finite lattice parameters integrability in either law suffices, since the two densities are strictly positive and continuous on compact sets. Write $\mathbb E^\pi_S X$ for conditional expectation under $\pi$ given $V_S$. Form
$$
      X_S=\sum_{R\subseteq S}(-1)^{|S|-|R|}\mathbb E^\pi_R X\; .
 \tag{2}
$$
Inclusion and exclusion gives $X=\sum_{|S|\leq m}X_S$, since a slot outside the support of an alternative cancels in its contribution to (2). Each $X_S$ is centred in every one of its variables under the corresponding marginal separately. A set $S$ occurs only if it is contained in a permitted alternative. If $X$ is invariant under independent gauge actions on the patches, so is each component.

Put $D_m(N)=\sum_{k=0}^m2^k\binom{N}{k}$ and $A=\sum_{|S|\leq m}\|X_S\|_{L^1(\pi_S)}$. We claim that, provided $4\epsilon D_m(N)\leq1/2$,
$$
                      A\leq4D_m(N)\,\mathbb E_\mu|X|\; .
 \tag{3}
$$
To verify this, write $w_S=d\mu_S/d\pi_S$. For $|R|,|S|\leq m$,
$$
 \mathbb E^\mu_R X_S=\int X_S\,\frac{w_{R\cup S}}{w_R}\,
                                              d\pi_{S\setminus R}\; .
$$
The right hand side means an integral in the unconditioned variables, keeping the common variables fixed. The remaining coordinates have already been integrated out. Consequently
$$
        \|\mathbb E^\mu_R X-\mathbb E^\pi_R X\|_{L^1(\pi_R)}
                                   \leq 4\epsilon A\; .
$$
Also $\|\mathbb E^\mu_R X\|_{L^1(\pi_R)}\leq 2\mathbb E_\mu|X|$, since $w_R\geq1/2$. Sum (2) with these estimates. We get $A\leq D_m(N)(2\mathbb E_\mu|X|+4\epsilon A)$, proving (3). Conversely $\mathbb E_\mu|X|\leq(1+\epsilon)A$ directly. No lower bound on the Gram matrix of an increasing list of alternatives is needed.

## 2. Application to the straight grids

Take the geometry of [the time-plane approximation](OPE_RG_PATCH_SPACES.md#1-the-two-approximation-problems) or more generally positions on the fixed spatial axis in a time window of length $C/j$ beginning at $a$. Allow all vertices in that window on the comparison grid $b=3\log_L j+O(1)$. One may take the union of all the positions used in different alternatives. There are at most $O(j^2)$ positions and distinct ones have spacing at least $c j^{-3}$. Keep a fixed patch radius in grid-$j$ units. If alternatives use different stencils at one position, enlarge to the same box of that radius. At large $j$ distinct patches are disjoint. Let $X$ be an invariant finite sum of terms using at most $m$ such patches each.

Apply [the joint density estimate, Section 6](OPE_RG_REAL_PATCHES.md#6-polynomially-small-gaps-and-the-exact-two-probe-rate) with $h=3$ on the unions of at most $2m$ patches. In the physical upper limits one may use $\epsilon=C_\zeta L^{-(8-\zeta)j}$ in (1) for all such subsets together, with any fixed small $\zeta>0$ and a sufficiently large constant. The positions were included in its supremum before the limits. As $D_m(N)$ grows only polynomially in $j$, (3) applies. It gives
$$
        \sum_{|S|\leq m}\mathbb E_{\mu_S}|X_S|
                               \leq C_m j^{2m}\mathbb E_\mu|X|\; .
 \tag{4}
$$
We can equivalently use the $\pi_S$ norms on the left. This proof does not use an RG expansion with $O(j^2)$ simultaneous slots. Only $2m$ slots were needed for each density ratio. Nor do we need $X$ itself to have a uniform limit as $K$ or the volume increases.

For an arbitrary component $X_S$ with $|S|\leq m$, approximate in product $L^1$ by functions constant on product partitions. The sum of the absolute rectangle costs is at most $\|X_S\|_{L^1(\pi_S)}$, as in [the joint-function argument](OPE_RG_REAL_PATCHES.md#5-arbitrary-functions-of-a-union). If desired one can centre each rectangle factor in its own marginal by applying the product of the centring projections. This costs at most $2^m$ and recovers $X_S$ since it is already centred in each variable. The empty component is the constant. These approximations pass to the actual pullbacks at fixed parameters and retain the coefficient bounds of the individual fits.

## 3. The ordinary output error below power eight

Take $0\leq p<8$ and impose just the one inequality
$$
                             \mathbb E_\mu |X|\leq L^{p j}\; .
$$
For $c_*>\max(0,p-4)\log L$ let $d(j)=\lceil c_*j/\log j\rceil$. There are $c,C>0$ such that
$$
 \boxed{\displaystyle
 \limsup_{T\to\infty}\limsup_{K\to\infty}
     \sup_X\operatorname{dist}_{*,K,T}
        \big([\widehat X],\mathcal V_{d(j),K,T}(ae_0)\big)
                                        \leq C e^{-c j}\; .}
 \tag{5}
$$
The supremum uses the fixed $m,r,C$ of the geometry, with $C$ in the right hand bound enlarged if needed. We use the same pullback of the entire signed sum through the original kernels as above.

Choose $\zeta>0$ small enough that $2(4-\zeta)>p$ and $c_*>(p-4+\zeta)\log L$. Use [the short reading](OPE_RG_SHORT_READING.md) and [the product fit](OPE_RG_REAL_PATCHES.md#2-simultaneous-replacement-of-normalised-factors) through sufficiently high fixed weight, with error $O(L^{-P j})$ for some $P>p+1$ on unit-marginal-mean-absolute products. Every nonconstant coefficient costs at most $C_\zeta L^{-(4-\zeta)j}$, and identity coefficients are bounded. The total price of the input factors is at most $C_m j^{2m} L^{p j}$ by (3)–(4). Thus the replacement errors tend to zero exponentially. In each product with two or more nonconstant labels the fixed polynomial vector norm costs at most a power of $j$ by the nearest-neighbour bound since the gaps are at least $c j^{-3}$. Such products can be omitted with exponentially small total error by the first strict inequality.

A single nonconstant surviving label is translated by at most $C/j$. Its Taylor remainder through ordinary weight $d(j)$ has norm at most $C'(C''/j)^{d(j)-d_A+1}$, by [the Hilbert Taylor estimate](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail) and P's physical derivatives. Summing with the preceding costs still gives exponential decay by the second strict inequality. The identity has no error. As usual the transfer to the physical upper limits uses the finite list of positions and the coefficient balls at fixed $j$ before increasing $j$. This proves (5).

[The fixed-placement argument](OPE_RG_MERGING_ALTERNATIVES.md) gives a relative estimate for any fixed finite power with additional restrictions on the geometry. [The several-gap theorem](OPE_RG_MULTIGAP_RATE.md) treats a growing set of alternatives and determines the upper root rate for the closed projection error.

The [analytic result at $p=8$](OPE_RG_POWER_EIGHT.md) uses a different hypothesis on the input. The present proof does not include that endpoint for arbitrary real measurable trials. At fixed $\delta$ the short reading loses a factor $L^{4\delta j}$ already at weight four.

## 4. Conversely, the real cost of a fitted ordinary field

Let $A$ be a fixed ordinary label of exact positive weight $d_A$. Suppose $U_{j,K}$ is any single retained representative on a fixed patch with pullback approximating that field in reflection norm at the fixed margin, in the physical limits followed by $j\to\infty$. Write $U_{j,K}^{\rm c}=U_{j,K}-\mathbb E U_{j,K}$. For every $\varepsilon>0$,
$$
       \liminf_{T\to\infty}\liminf_{K\to\infty}
         \mathbb E|U_{j,K}^{\rm c}|
                      \geq c_\varepsilon L^{(d_A-\varepsilon)j}
 \tag{6}
$$
for large $j$. This assertion is uniform on the moving placements above when the approximation is uniform. We do not assume a bound on the mean being subtracted.

Indeed the distance of the target to the span of weight $d_A-1$ is bounded below by a positive constant from the limiting single-field Gram matrix. Translation continuity gives a common lower bound near the prescribed point. The centred representative therefore has distance bounded below in the same limits, since the identity is among the allowed lower fields. For any unit-mean-absolute patch function [the short reading](OPE_RG_SHORT_READING.md) gives distance at most $C_\varepsilon L^{-(d_A-\varepsilon)j}$ to this lower span. Take the desired fitting accuracy above $d_A$, take $\delta$ and the coefficient loss small for weight $d_A$, and sum over the remaining finite number of fitted labels of weight at least $d_A$. The physical norms of those labels are bounded at the fixed margin. Dividing the centred representative by its mean absolute value proves (6), with the zero case excluded by the same lower bound.

For the specific [fitted representatives](OPE_RG_RETAINED_ACCURACY.md#3-matching-in-the-opposite-direction) the reverse inequality with exponent $d_A+\varepsilon$ holds for every $\varepsilon>0$, with its own constant. To see that a single choice of representatives suffices, first choose a fixed high fitting dimension for the desired accuracy. Keep all those controls, and the original microscopic prescription above $j$, unchanged. The sharper estimate of the incoming column at $j$ in [P, lines 2163–2165](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2163) is a change of estimating norm. Substituting that bound in the backward sum (4) of the replacement proof gives $\|U_{j,K}\|_\infty\leq C_\varepsilon L^{(d_A+\varepsilon)j}$ for the same fit. This step does not require a new feedback for each $\varepsilon$.

## 5. The coefficient loss is realised in the Chebyshev observation

Take the retained sum [of the two-patch test](OPE_RG_LOG_DISTANCE.md#1-a-retained-approximation-with-a-fixed-power-cost) for two labels of exact positive weights $d_A,d_B$. Write $N_j$ for the largest power of $L$ at most $\lambda j$, with $\lambda>0$ fixed. Denote its coefficients by $p_{j,i}$ and use the fixed stencils and fitted representatives there. In this section write
$$
   Z^*=\sum_i p_{j,i}U(V_0)V_i'(V_i)\;,\qquad
   A_j=\sum_i|p_{j,i}|\; .
$$
Here $V_0,V_i$ denote the patch variables on the common retained grid at the first and the successive alternative second positions. $U,V_i'$ are the actual fitted single observables. No two distinct second positions coincide. Their minimum spacing is a fixed multiple of $N_j^{-2}$ and they all lie on a grid of index $3\log_L j+O(1)$. Thus the hypotheses of Section 2 hold with $m=2$. Let $\varphi$ be the nonzero smooth even test and $R$ its actual support radius. Use the grid parameter $l_0$ of that test and put $\kappa=(R\sqrt{l_0}/2)\log(3+\sqrt8)$.

In (2) the component on $\{0,i\}$ is exactly
$$
             (Z^*)_{\{0,i\}}=p_{j,i}\,(U-\mathbb EU)
                                        (V_i'-\mathbb EV_i')\; .
$$
Indeed all the other alternatives are killed by centring in variable $i$, and the means are the true one-patch marginals. Its product $L^1$ norm factors. Hence (3) and (6) give the lower bound below, and the supremum estimates at the end of Section 4 give the upper bound. For every fixed $\varepsilon>0$, in the corresponding lower and upper physical limits,
$$
 \frac{c_\varepsilon A_j}{(1+j)^2}L^{(d_A+d_B-2\varepsilon)j}
       \ \leq\ \mathbb E_\mu |Z^*|\
       \leq C_\varepsilon A_j L^{(d_A+d_B+2\varepsilon)j}\; .
 \tag{7}
$$
The appearance of $(1+j)^2$ uses only the number of alternative positions, which is $O(j)$ for this test. It has no cost in the exponent. By [the Chebyshev coefficient theorem](OPE_RG_GAP_COST.md#3-application-and-limitation) $\log A_j=\kappa N_j+o(N_j)$. Consequently
$$
 \boxed{\displaystyle
 \lim_{j\to\infty}\limsup_{T\to\infty}\limsup_{K\to\infty}
 \left|\frac{\log\mathbb E_\mu |Z^*|}{j}
        -(d_A+d_B)\log L-\kappa\frac{N_j}{j}\right|=0\; .}
 \tag{8}
$$
The bounded rounding ratio $N_j/j$ need not have a limit, so it is kept inside the absolute value. The lower bound alone holds for other accurate single representatives with the stated uniformity, even if the hypothesis giving the reverse exponent is dropped.

This gives a restriction on the actual trial, beyond an upper bound from the absolute sum of its coefficients. For two weight-four labels $N_j/j>\lambda/L$ and $\kappa>0$. Thus the exponent of its true mean absolute size is separated from eight by a positive amount for each fixed $\lambda$, although its reflection norm stays bounded. In particular the estimate below power eight in Section 3 cannot be applied to this trial by changing the cost to the mean absolute value of the signed sum. Equation (8) concerns this representation of a vector. It gives no lower bound on the error of the best different representation from the ordinary single-field space.
