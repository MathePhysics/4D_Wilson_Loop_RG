# The exact error rate for several independent gaps

Fix $m\geq2$ and a compact box of shapes $Y=[c_1,c_2]^{m-1}$ with $0<c_1<c_2$. The input at shape $y$ has successive time gaps $ty_i$, first time $a>0$ and one spatial position. We determine the upper exponential rate of the ordinary single-field error for **arbitrary signed sums** of retained patch functions subject to one mean bound. There is no bound on the number of alternatives. Each alternative uses at most $m$ positions, and there is a fixed bound on its patch radius before taking the rate.

The result uses [the coefficient comparison at a short distance](OPE_RG_SHORT_READING.md), [the joint density estimate](OPE_RG_REAL_PATCHES.md) and [the signed mean estimate](OPE_RG_SIGNED_MEAN.md). The position derivative argument for coalescing alternatives is not needed in this calculation.

## 1. A simultaneous support parameter

In one infinite-volume polynomial reflection space fix an ordered tuple $\mathbf A=(A_1,\ldots,A_m)$ of ordinary basis labels including the possibility of identities. Write $Q=1-P_{\rm sing}$ for projection off the closed ordinary single-field space. Let $v_a(y,t)$ be the ordered vector and $f_a(y,t)=Qv_a(y,t)$. We use a distribution $W_a$ with values in the Banach space $C(Y,\mathcal H_{\rm poly})$ so that a **single** support bound controls the whole compact box. All distributional statements below refer to a real auxiliary variable $u$.

For integer $k\geq0$ use the band $P_k=\mathbf1_{\{k\leq H<k+1\}}$. Insert bands between all the fields and at the output. The incoming vector is the vacuum in band zero. The blocks $C^i_{k l}$ of [the padded product calculation](OPE_FILTERED_PRODUCTS.md#2-meaning-of-a-multiplier-on-an-energy-chain) obey polynomial bounds at the fixed labels. With $\mathbf k=(k_0,\ldots,k_{m-1},0)$, denote by $\mathcal R_{\mathbf k,a,y}(h)$ the corresponding chain with left heat $e^{-aH}$ and scalar multiplier
$$
                          h\left(\sum_{i=1}^{m-1} y_i E_i\right)\; .
$$
Here $E_i$ belongs to the band $k_i$ between $A_i,A_{i+1}$. We specify this prescription for smooth $h$ of rapid decrease with its derivatives on the positive ray.

Write $b_y=\sum_i y_i k_i$ with the sum over the inner indices. Choose a smooth compactly supported cutoff $\chi$ equal to one on a neighbourhood of $[0,(m-1)c_2]$. Use the Fourier integral of $g_y(x)=\chi(x)h(b_y+x)$ in the variable $x=\sum_i y_i(E_i-k_i)$. Extend $h$ smoothly to a fixed interval on the left of zero if needed. Each Fourier exponential inserts $e^{i\omega y_i(H-k_i)}$ on its own band with norm one. The $L^1$ norm of the Fourier transform is bounded by a constant times the supremum of $h$ and its first two derivatives in the cutoff interval about $b_y$. This follows by two integrations by parts outside $|\omega|\leq1$. The chain prescription agrees with ordinary bandwise spectral multiplication for exponentials and is independent of the cutoff and extension. Indeed approximate the spectral variable on each bounded band by a finite step function. For finite partitions these statements are identities on each tuple of subbands. Operator-norm convergence for each fixed Fourier parameter and the integrable Fourier bound then prove the assertions. This procedure avoids assigning an operator norm to an arbitrary bounded function of several spectral variables.

For $\varphi$ Schwartz put
$$
 h_\varphi(E)=\int_{\mathbb R}\varphi(u)\cos(u\sqrt E)\,du\;,\qquad
             W_a(\varphi)(y)=Q\sum_{\mathbf k}\mathcal R_{\mathbf k,a,y}(h_\varphi)\; .
 \tag{1}
$$
On $E\geq1$ integration by parts gives arbitrary polynomial decay for the function and the first two derivatives. Near zero use evenness of the cosine and Taylor remainders, bounded by the corresponding finite moments of $|\varphi|$. For a $C^2$ extension near zero one may use the second Taylor polynomial there. These estimates use finitely many Schwartz seminorms at each decay order. Since $b_y\geq c_1\sum_{i=1}^{m-1}k_i$, the chain norm is bounded, uniformly in $y$, by a fixed product of polynomial band costs times $e^{-ak_0}$ and an arbitrary inverse power of $1+\sum_{i=1}^{m-1}k_i$. This is summable. Each chain is continuous in $y$ by its Fourier formula so (1) defines a continuous even tempered distribution with the stated values.

Take $S_{\mathbf A,Y}$ to be the distance of its support from zero, with $\infty$ for the zero distribution. Pairing with the normalised Gaussian gives
$$
             f_a(\cdot,t)=\frac1{\sqrt{4\pi t}}
                            W_a(e^{-u^2/(4t)})\; .
 \tag{2}
$$
The scalar multiplier on the right is exactly the product of all the heat factors. The support is independent of $a$ by injective heat padding, since $P_{\rm sing}$ reduces the heat semigroup. It is the closure of the union of the supports obtained at the individual shapes, since point evaluations separate continuous functions.

The proof of [the one-gap support formula](OPE_GAP_SUPPORT.md#2-a-support-formula-using-only-reciprocal-integer-gaps) applies in this Banach space and gives
$$
       \limsup_{n\to\infty}\left(\sup_{y\in Y}\|f_a(y,1/n)\|\right)^{1/n}
                               =\exp(-S_{\mathbf A,Y}^2/4)\; .
 \tag{3}
$$
To recall the reverse implication, map the distribution by $x=e^{-u^2/4}$ with multiplier $x$. The upper endpoint of the compact support is $e^{-S_{\mathbf A,Y}^2/4}$ by evenness, including for jets at zero. Its $k$th moment is $\sqrt{4\pi/(k+1)}f_a(\cdot,1/(k+1))$. A strictly smaller upper root limit would extend its Cauchy transform across the interval at the upper end of the support. Pair the jump of that transform with smooth scalar tests and use convergence of the Poisson integrals in the finitely many required derivatives. This would remove that interval from the support. All operations work in the Banach norm, or by scalarisation against its continuous dual. In particular (3) does not take the supremum of nonuniform errors at the different shapes.

## 2. Sampling the shape box on retained vertices

Take a compatible index $b=3\log_L n+O(1)$ and put $Y_n=Y\cap(nL^{-b}\mathbb Z)^{m-1}$. Choose $a$ native. The time gaps $y_i/n$ for $y\in Y_n$ are then on the $b$ grid. The upper root in (3) is unchanged if $Y$ is replaced by $Y_n$ on the left.

For a proof, in each shape parameter take a fixed complex neighbourhood of its real interval with real part at least $c_1/2$. The band sum for the product of heat factors with these complex parameters is norm holomorphic there with bound $C n^P$ by geometric summation of the polynomial costs against $\exp(-c_1\sum_i k_i/(2n))$. Projection preserves this bound. In one variable use the nearest $N=\lfloor n/\sqrt{\log n}\rfloor$ consecutive allowed nodes on one side of the point, choosing the longer side of the interval. Their spacing is $O(n^{-2})$. The sum of the absolute Lagrange coefficients is at most $C^N$, by the factorial denominator for equispaced nodes. The interpolation remainder is at most $C n^P (C N n^{-2})^N$ by Cauchy on a fixed radius and the divided-difference formula. Apply in the $m-1$ variables successively. The sum of absolute interpolation coefficients is at most $C^{(m-1)N}$ and the total error at most $C n^P C^{(m-1)N}(C N n^{-2})^N$. The former has $n$th root tending to one and the latter has $n$th root tending to zero. This proves the sampling assertion with no loss in the exponential constant.

## 3. The retained measurement

Fix $\eta>0$ and a cost exponent $p\geq0$. Let $j=\eta n+O(1)$ on the common progression. At radius $r$ allow finite sums $X$ of gauge invariant functions of the retained patches, with each summand supported on one of the lists at $y\in Y_n$, or any subset of that list. Use the whole-sum bound
$$
                                  \mathbb E|X|\leq L^{p j}\; .
$$
The choice of functions is arbitrary in the true joint $L^1$ at the finite parameters. They may be chosen after fixing $n,T,K$. Write
$$
 \begin{aligned}
 E_{n,r,p}(\eta)
      &=\lim_{d\to\infty}\limsup_{T\to\infty}\limsup_{K\to\infty}
          \sup_X\operatorname{dist}_{*,K,T}
                  \big([\widehat X],\mathcal V_{d,K,T}(ae_0)\big)\;,\\
 B_{m,p}(\eta)
      &=\sup_{r\in\mathbb N}\limsup_{n\to\infty} E_{n,r,p}(\eta)^{1/n}\; .
 \end{aligned}
 \tag{4}
$$
The observation is pulled back using the unmarked kernels. The volume sequence and the ordinary single-field space are the ones in (1). The limit in $d$ is taken at each $n$. Thus (4) concerns the closed projection error. It is not an assertion about any one prescribed increasing sequence of finite output weights.

**Theorem.** Put $w(\mathbf A)=\sum_i d_{A_i}$ for a tuple in a nested ordinary basis. Then
$$
          \boxed{\displaystyle
 B_{m,p}(\eta)=
      \sup_{\mathbf A} L^{\eta(p-w(\mathbf A))}
                              \exp(-S_{\mathbf A,Y}^2/4)\; .}
 \tag{5}
$$
For $m=2$, $Y=[1,2]$ and $p=0$ this gives the rate of [the two-probe estimate](OPE_RG_PROBE_RATE.md#6-keeping-the-individual-output-weights), now allowing signed sums with a bound on their final mean. Indeed the support distance at shape $y$ in that case is $S_{AB}/\sqrt y$, so the infimum is at $y=2$.

**Proof of the upper bound.** By homogeneity first take $p=0$. There are only $O(n^2)$ possible distinct patch positions on the axis for fixed $m$. They have minimum distance at least $c n^{-3}$. The common grids may be refined by a bounded number of steps at fixed $\eta$ for the density comparisons. By [the signed decomposition](OPE_RG_SIGNED_MEAN.md#1-an-estimate-for-overlapping-alternatives) and [the density comparison on small subsets](OPE_RG_REAL_PATCHES.md#6-polynomially-small-gaps-and-the-exact-two-probe-rate), the sum is a combination of terms on subsets of allowed placements, with sum of product $L^1$ costs bounded by a polynomial in $n$. The rank of the partition approximations to those terms is immaterial.

Fit the factors with $\delta,\varepsilon>0$ fixed and accuracy $L^{-Pj}$ for a fixed $P>0$. The error after the sum costs at most a polynomial times this amount. By [the individual coefficients](OPE_RG_SHORT_READING.md#1-result) a fitted term of tuple $\mathbf A$ costs at most $C L^{-((1-\delta)w(\mathbf A)-m\varepsilon)j}$ times the input factor costs. Include identity slots wherever they were omitted. All weights lie in a fixed finite list at these choices. At each fixed $n$ the coefficient balls are bounded and there are finitely many placements. Transfer their quadratic errors to the limiting Gram entries, then project through increasing $d$, as in [the analytic probe calculation](OPE_RG_PROBE_RATE.md#3-upper-bound-from-the-two-independent-fits). No estimates uniform in $d$ of a marked update are used in that projection.

By (3) and Section 2, taking upper $n$th roots gives a bound independent of the fixed radius,
$$
 \max\left\{L^{-\eta P},
 L^{m\eta\varepsilon}\sup_{\mathbf A}L^{-\eta(1-\delta)w(\mathbf A)}
                                      e^{-S_{\mathbf A,Y}^2/4}\right\}\; .
$$
Only now was the finite set enlarged. For $\delta\leq1/2$ terms of weight greater than $w$ in the supremum cost at most $L^{-\eta w/2}$ before the common factor. Hence sending $P$ to infinity and $\varepsilon,\delta$ to zero gives the upper bound of (5) at $p=0$.

**Proof of the lower bound.** Take one fixed tuple with $S_{\mathbf A,Y}<\infty$. Use [the high-accuracy replacement](OPE_RG_RETAINED_ACCURACY.md#1-the-estimate) with inverse-mesh accuracy exponent $P$ such that $L^{-\eta P}<e^{-S_{\mathbf A,Y}^2/4}$. All the gap configurations on $Y_n$ meet the spacing and alignment conditions. Choose the fixed stencils and their common radius, allowing separate fixed accuracy orders for the labels if needed. By [P, lines 2163–2165](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2163) in the incoming estimate, the real supremum of the product is at most $C_\varepsilon L^{(w(\mathbf A)+m\varepsilon)j}$ for every fixed $\varepsilon>0$. For identity slots use the constant directly. Divide the product by this bound to get a unit-mean trial in (4). At each fixed $n$, the physical distance of the original tuple to the ordinary closed span is at most the replacement error plus this multiplier times the limiting worst trial error. Take the maximum over $Y_n$, use (3) with the sampling assertion and the strict choice of $P$, and let $\varepsilon\downarrow0$. Taking the supremum over tuples proves (5) at $p=0$. Both the distance to a linear space and the mean bound are homogeneous, so $E_{n,r,p}=L^{pj} E_{n,r,0}$. This proves the full formula. $\square$

## 4. Threshold and what is still unknown

Define the critical cost
$$
        p_{\rm crit}(\eta,m,Y)=
        \inf_{\mathbf A}\left(w(\mathbf A)
                    +\frac{S_{\mathbf A,Y}^2}{4\eta\log L}\right)\; .
 \tag{6}
$$
Infinite values are allowed. The rate in (5) is $L^{\eta(p-p_{\rm crit})}$. At each fixed radius every smaller cost gives exponential convergence in the closed single-field error. Above a finite critical cost some fixed-radius trials have exponentially growing absolute error along a subsequence. They are not required to have bounded reflection norm. At equality the rate alone does not determine convergence. The independent finite-cutoff result [below eight](OPE_RG_SIGNED_MEAN.md#3-the-ordinary-output-error-below-power-eight) has stronger quantifiers about the output weight in that range.

Across a box with nonempty interior, $S_{\mathbf A,Y}=\infty$ exactly when the projected complement of that tuple vanishes for all positive ordered gaps. For the forward implication use (2), then analytic continuation from the open set of gaps. The reverse implication follows from (3) or the support identity. If the times of the first nonidentity field change due to initial identity slots, common translation and injectivity of $T(t)$ remove the extra initial gap. Tuples of at most one nonconstant slot have zero defect. Thus $p_{\rm crit}\geq8$. If every pair is saturated then all polynomial products are saturated by the [ordinary four-point reduction](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity), so $p_{\rm crit}=\infty$ for every $m$. Conversely for any one $m\geq2$ an infinite critical cost forces pair saturation by including identities in the remaining slots.

Equation (6) is an exact threshold formula with unknown support data. It does not give a finite critical cost in Yang–Mills theory, nor prove that the cost is infinite.
