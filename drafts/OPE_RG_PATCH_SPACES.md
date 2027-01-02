# How many ordinary insertions can be recovered from shrinking retained patches?

We compare two classes of observables of the retained field. Both classes allow arbitrary functions of finitely many links, and a power bound on the mean absolute size. In one class the positions are inside a ball of radius $O(s_j^\alpha)$ with fixed $\alpha>0$. In the other they are on successive time planes with gaps comparable to $1/j$, where $s_j=L^{-j}$. We give the exact limiting approximation error in terms of the ordinary reflection subspaces. This comparison does not presuppose that those subspaces are distinct.

## 1. The two approximation problems

Use units $u=1$, a fixed native centre $x=ae_0$ in the positive half, the common retained grids of P, and one periodic infinite-volume limit containing the physical fields. Let $\mathcal H_m$ be the closed span of polynomial lists of at most $m$ entries at arbitrary distinct positive-time positions, including the vacuum. In particular $\mathcal H_1=\mathcal V$, the closed span of ordinary single labels at $x$. Write $\Pi_m$ for its projection. A vector $[X]$ to be tested can be any fixed polynomial list, finite linear combination or permitted mixed list in the same representation with its stated mixed Gram limits.

Fix a positive integer $m$, constants $\lambda>0$, $0<\alpha\leq1$, and a mesh index $b_j$ equal to $3\log_L j$ rounded up to the next compatible grid. Put $N_j$ equal to the largest power of $L$ at most $\lambda j$. Let $r$ be a fixed positive integer. An alternative is an invariant integrable function of up to $m$ patches of retained links, each in a box of radius $r$ in $j$-grid units. For the two classes specify the following centre positions.

* In $\mathcal P^{\rm near}_{j,m}(r,p)$ the patch centres are $s_j$-vertices within $r s_j^\alpha$ of $x$. Overlap is allowed.
* In $\mathcal P^{\rm time}_{j,m}(r,p)$ the first centre is $x$. Subsequent centres lie on the same time axis with positive gaps in $[2/N_j,3/N_j]$, integer multiples of $s_{b_j}$. Use any number from one to $m$ of these positions.

Allow finite sums over alternatives with $\sum_\omega\mathbb E|F_\omega|\leq s_j^{-p}$ for fixed $p\geq0$. In this sum the index just enumerates the alternatives. The bound uses the **actual joint marginal within each alternative**, before cancellations between alternatives. The trial vector is the microscopic pullback of the sum by the unmarked conditional kernels, denoted by $[\widehat F]$. The enlargements stay in the half for sufficiently fine grids. All numerical values may be chosen separately at each geometry. The power and radius are fixed before the limits.

For either class $\mathcal P$ put
$$
 E_{\mathcal P}(X)=
  \inf_{r,p}\limsup_{j\to\infty}\limsup_{T\to\infty}\limsup_{K\to\infty}
     \inf_{F\in\mathcal P_{j,m}(r,p)}
                \|[X_K]-[\widehat F]\|_{*,K,T}\; .
 \tag{1}
$$
Use the chosen volume sequence. Here $K$ is taken first, then $T$, then the retained mesh. We do not interchange the volume limit with a projection onto infinitely many labels.

**Proposition.** With the same input in (1) the two errors are
$$
 \boxed{\displaystyle
 \begin{aligned}
 E_{\mathcal P^{\rm near}}(X)&=\|(1-\Pi_1)[X]\|\;,\\
 E_{\mathcal P^{\rm time}}(X)&=\|(1-\Pi_m)[X]\|\; .
 \end{aligned}}
 \tag{2}
$$
These identities also hold using the corresponding lower limits. For a polynomial input of length at most $m$ the second error is zero, including when some of its input times agree. In particular the second class recovers every correlation of that input with any fixed admissible opposite list.

## 2. Lower bounds from the actual marked iteration

For the first line use [the separated-patch estimate](OPE_RG_SEPARATED_PATCHES.md) and its [uniform version](OPE_RG_UNIFORM_PATCHES.md). The number of links in each alternative is bounded solely in terms of $m,r$. Apply the estimate at power zero separately to each alternative divided by its mean absolute size, omitting zero functions. Choose its accuracy exponent larger than $p+1$. Summing the errors gives $O(s_j)$ in distance to a single finite ordinary span at $x$, uniformly in the stated order of limits. At each fixed $j$ the finite Gram limit and then the limit in $j$ give the first lower bound. A finite subset of independent limiting columns suffices for the fixed-weight single space, using P's rank theorem.

For the second line the same conclusion holds with **products** of at most $m$ ordinary fields through a fixed weight at their respective centres. We give the argument since the inputs are arbitrary joint functions.

For a unit-mean alternative use [the Haar projection by components](OPE_RG_SEPARATED_PATCHES.md#2-removing-the-dependence-on-the-positions-from-the-initial-bound), grouping the links by patch. Their vertex sets are disjoint for large $j$. A basis can therefore be gauge averaged separately in each patch. At projection error at most $s_j^{p+2}$ the sum of the products of the component chart norms times the absolute coefficients is at most $C L^{B j}$ for fixed $B$. Apply the single-site ordinary matching of [the fixed-patch proof](OPE_RG_FIXED_PATCH.md#3-matching-the-whole-analytic-row-at-fixed-weight) **separately** in each patch, using end grid $b_j$. The fitting section now comes from the microscopic column through a fixed $D$. All centres are retained there. At $j$ the projected patch term has its own norm unit $U$ and the microscopic fit at that grid costs at most $C_D U$, by the backward sum (6) of that proof.

In the difference of products keep at least one difference and the other unmatched original patch terms, as in (5) of [the simultaneous estimate](OPE_RG_RETAINED_ACCURACY.md#4-simultaneous-differences-on-the-actual-quotient). For the unchanged patch terms one can use the same high-order maps until $b_j$. Their forward norm grows at most by $C_D M^{k}$ for $k=(j-b_j)/m_0$ steps. Indeed the two inequalities [P, lines 1093–1098](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1093) in the sum norm $|\pi F|+w(F)$ give a per-step bound at most $1+2\varepsilon$, which can be chosen below $M$. The factor $C_D$ accounts only for the fixed equivalences. Use units $C_D M^k U$ at $b_j$ for each such term. For a difference use $C_D M^{-k(D+1/4)}U$. Before $j$ the microscopic fit in that slot has the backward allowance of the section. At $j$ and throughout the remaining controlled segment the spacings are at least those of the last grid, of order $j^2$ cells there. The separated induction, the crude continuation to a fixed stop and the reflected copy estimate are the same as in the proof of the simultaneous estimate. For clarity, a retained patch input present at $j$ has no source variable before $j$ and its dependence region misses every differentiated link of a different slot. This justifies the mixed choices of retained and microscopic columns in the telescope.

The total norm error from fitting the projected terms of one unit-mean alternative is consequently at most
$$
 C_D L^{B j+(m-1)(j-b_j)-(D+1/4)(j-b_j)+C_D' b_j}\; .
 \tag{3}
$$
The constants are uniform in the period by [the fixed physical cell argument](OPE_RG_UNIFORM_PATCHES.md#3-the-pressure-cost-and-final-integral). The same array works here because each copy has at least one difference. Choose $D>B+m+p+2$ before sending $j$ to infinity. As $b_j=o(j)$, this gives a vanishing error even after summing the alternatives with their prescribed mean bound.

At fixed $j$ all the positions, local stencils and fitted weights in this comparison form finite lists. Coefficients of the ordinary products obtained by the preceding construction are bounded in absolute sum by a finite $C_j$ uniformly at late cutoffs and large periods. This follows by taking their bounded readings at $b_j$ down to a fixed calibration end, then applying the fixed calibration inverse as in [P, lines 1393–1397](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1393). This estimate need not be uniform in $j$. Thus convergence of the finite Gram entries implies convergence of the quadratic errors uniformly on these coefficient balls, even if the limiting Gram matrices have dependent columns. Each limiting combination belongs to $\mathcal H_m$. This proves the second lower bound without assuming injectivity on all finite product tensors.

## 3. The upper bound for a single patch

Every fixed finite ordinary single-field combination has a retained auxiliary representative in one fixed patch with an allowed power by [P, lines 1399–1407](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1399). Equivalently one can use [the high-accuracy replacement](OPE_RG_RETAINED_ACCURACY.md) with one slot and the uniform period bound. The power or radius can be increased for each new finite approximation before the limits in (1). This proves the upper bound for $\mathcal P^{\rm near}$ and for $m=1$ in the time class.

## 4. The upper bound for the time class

We work first on the infinite-volume polynomial cyclic space. Consider a strictly ordered product with $m$ fixed labels at spatial zero, first time $a$ and positive intervening times $\tau_1,\ldots,\tau_{m-1}$. Use energy bands $P_k$ and the time-zero blocks $C^i_{kk'}$ defined by [the padded interval construction](OPE_FILTERED_PRODUCTS.md#2-meaning-of-a-multiplier-on-an-energy-chain). For point labels their norms are bounded by $C(2+k+k')^{d_i+\epsilon}$. For scalar functions of nonnegative energy use
$$
       \|f\|_B=\sum_{k\geq0}(1+k)^B
                         \sup_{k\leq E\leq k+1}|f(E)|\; .
$$
Take $B$ larger than all sums of adjacent label weights plus two, with $0<\epsilon<1/2$. The vector expression in interval notation
$$
       \mathscr R(f_1,\ldots,f_{m-1})
          =e^{-aH}A_1 f_1(H)A_2\cdots f_{m-1}(H)A_m\Omega
$$
is defined by the absolutely convergent band sum. Indeed split each factor $2+k+k'$ by $2(1+k)(1+k')$, pay the exterior index by $e^{-ak}$, and use band zero on the vacuum. This gives
$$
        \|\mathscr R(f_1,\ldots,f_{m-1})\|
                     \leq C_{a,\mathbf A}\prod_i\|f_i\|_B\; .
 \tag{4}
$$
Here all multipliers are functions of a single intermediate energy. There is no assumption of a discrete spectrum. For $f_i(E)=e^{-\tau_i E}$ the formula agrees with the original list vector by padding. No product of sharp-time operators on an unspecified domain is taken.

For a fixed even smooth function $\chi$ equal to one on $[-1/2,1/2]$ and supported strictly inside $(-1,1)$ put
$$
 \varphi_{i,R}(v)=(4\pi\tau_i)^{-1/2}e^{-v^2/(4\tau_i)}\chi(v/R)\;,\qquad
 h_{i,R}(E)=\int_{\mathbb R}\cos(v\sqrt E)\varphi_{i,R}(v)\,dv\; .
$$
For $R\geq1$ the Fourier transform of the discarded Gaussian has bound $C_N e^{-cR^2}(1+\sqrt E)^{-N}$ by integration by parts. The same bound on the $L^1$ norm of each derivative of the discarded part follows by retaining half of the Gaussian on $|v|\geq R/2$. Hence
$$
                 \|h_{i,R}-e^{-\tau_i\,\cdot}\|_B
                                      \leq C e^{-cR^2}\; .
 \tag{5}
$$
Choose $l_0$ to be the least nonnegative power of $L$ with $l_0\geq R^2/4$. For each gap take the signed polynomial from [the gap representation](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions) at parameter $N_j$, test $\varphi_{i,R}$ and time increment $1/(l_0 N_j^2)$. Its multiplier $f_{i,j}$ satisfies
$$
 \begin{aligned}
   f_{i,j}(E)&=\sum_k p_{i,j,k}\exp\big(-(2/N_j+k/(l_0 N_j^2))E\big)\;,\\
   \|f_{i,j}-h_{i,R}\|_B&\leq C_{B,R}/N_j\;,\\
   \sum_k|p_{i,j,k}|&\leq C_R\exp(C R^2 N_j)\; .
 \end{aligned}
 \tag{6}
$$
The second bound follows directly from the periodisation proof there by choosing the inverse powers larger than $2B+8$. For $hE>1$ with $h=1/(l_0 N_j^2)$ the real Chebyshev sum is bounded and $e^{-2E/N_j}$ gives the exponential tail. For the last bound use $\mathsf T_k(3)\leq(3+\sqrt8)^k$ and $R\sqrt{l_0}\leq C_L R^2$.

Apply (4) and telescope in the fixed number of slots. The resulting vector differs from the ordered target by at most $C e^{-cR^2}+C_R/N_j$ for large $j$. On expanding the product, each alternative is a list at allowed times. Indeed the gaps are between $2/N_j$ and $3/N_j$ and are multiples of $s_{b_j}$ eventually for each fixed $R$. There are at most $C_R j^{m-1}$ alternatives, and the sum of the absolute coefficients is bounded by $C_R L^{C_1 R^2 j}$.

At each fixed $j$ this comparison of **original polynomial lists** passes through the two inner limits in (1) by their finite Gram limits. Replace every entry by its retained representative of [the prescribed-accuracy proposition](OPE_RG_RETAINED_ACCURACY.md#1-the-estimate). Choose accuracy $P>C_1R^2+1$ and use the [uniform-period bound](OPE_RG_UNIFORM_PATCHES.md). The total replacement error tends to zero. In each alternative the joint mean absolute size is bounded by the product of the individual suprema from (1) of that proposition. Thus for some fixed $p_0,C_2$ the required power can be taken
$$
                           p=p_0+C_2 R^2\; .
$$
The stencil radius can depend on $R$. For this fixed ordered target the final approximation error is therefore at most $C e^{-cR^2}$, with a power cost linear in $R^2$ after enlarging the fixed stencil.

By [the several-point density argument](OPE_SEVERAL_POINTS.md#1-fixed-output-positions), products at any fixed set of $m$ distinct positions with all derivative labels span $\mathcal H_m$ after closure. We may fix just the ordered positions above. The proof uses analyticity of the independent translated positions, including distinct equal-time configurations, and the actual physical derivative matrices of P. For a finite linear combination of the ordered targets take a common radius and a larger power. Thus any vector in $\mathcal H_m$ can be approximated to any prescribed tolerance in (1). Apply this to $\Pi_m[X]$ and use the triangle inequality with the finite Gram limits. This proves the upper bound and completes (2). $\square$

For the time class one may equivalently impose the power bound on the final mean absolute value in (1) instead of the sum of the absolute costs. In fact [the signed decomposition](OPE_RG_SIGNED_MEAN.md#2-application-to-the-straight-grids) recovers a decomposition with only a polynomial loss in $j$. Its components are supported within allowed alternatives. That loss fits a slightly larger fixed power, permitted by the outer infimum.

## 5. What would settle the single-field question

For $m=2$ the near class always gives precisely the distance to $\mathcal V$. The time class gives zero error for every polynomial pair. Thus **equality of the two approximation errors on the time-axis basis pairs** would prove the [ordinary four-point identity](OPE_PAIR_CRITERION.md#1-a-single-pair-of-positions-suffices), and then the ordinary expansion for arbitrary finite polynomial products. Conversely ordinary completeness would give equality on all input vectors in (2). The argument proves neither equality nor strict inequality of the two classes in the limit.

For analytic products satisfying the smaller cost bound in [the power-eight calculation](OPE_RG_POWER_EIGHT.md), the time class also has a vanishing error to the ordinary single span. That estimate has the extra analytic norm hypothesis and a prescribed maximum power. It does not apply to the unrestricted infimum over powers in (1).

The position dependence in the time class is essential to its construction. If one tries to make the same scalar approximation with gaps $o(1/j)$ while keeping coefficient cost $L^{O(j)}$, the [Fourier support argument](OPE_RG_GAP_COST.md) obstructs that particular route. This is no impossibility result for general interacting polynomial trials.
