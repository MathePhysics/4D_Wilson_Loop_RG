# Two retained patches at logarithmic separation

Put $s_j=L^{-j}$. The distance $1/j$ below is inverse logarithmic in the inverse mesh. We keep P's retained grid $j$ distinct from the reciprocal gap parameter of the signed test. The [accuracy estimate](OPE_RG_RETAINED_ACCURACY.md) makes the test available on that grid with a fixed power bound on its coefficients. This gives a necessary two-patch signal for any failure of ordinary completeness.

## 1. A retained approximation with a fixed power cost

Use the signed pair $Z_{n,K}$ of [the exterior calculation](OPE_RG_EXTERIOR_TEST.md#1-a-quantitative-estimate-independent-of-the-period) with no subtraction. Write $Z_T$ for the continuum limit of the signed sums as $n\to\infty$ at period $T$, and $Z=\mathcal R_a(h_\varphi)$ in the chosen infinite-volume state. The two labels $A,B$, the native time $a$, the real even test $\varphi$ and the power of $L$ denoted $l_0$ in that calculation are fixed. Set
$$
              \kappa=\frac{R\sqrt{l_0}}2\log(3+\sqrt8)
$$
with $\operatorname{supp}\varphi\subset(-R,R)$. By [the absolute coefficient estimate](OPE_RG_SIGNED_PAIR.md#1-ordering-the-limits) the sum for parameter $m$ costs at most $C e^{\kappa m}$.

Choose any fixed $\lambda>0$. For the common retained indices $j$ choose $m=m(j)$ the largest power of $L$ at most $\lambda j$. Thus $\lambda j/L<m\leq\lambda j$. The allowed gaps are
$$
 t_i=2/m+i/(l_0 m^2)\;,\qquad 0\leq i\leq l_0 m\;,\qquad
                     \frac{2}{\lambda j}\leq t_i\leq\frac{3L}{\lambda j}\; .
 \tag{1}
$$
The positions $ae_0$ and $(a+t_i)e_0$ are retained at a common compatible $b=2\log_L m+O(1)$, with lower separation in $b$-units of order at least $m$. The integer in the bounded adjustment is fixed sufficiently large for the mesh and alignment. Each alternative uses just its own two positions.

Fix any desired power $P_0>0$. Use the low-weight exponents $p_A>d_A+1/8$, $p_B>d_B+1/8$ of [the replacement proposition](OPE_RG_RETAINED_ACCURACY.md#1-the-estimate), and choose its accuracy
$$
                    P>P_0+\kappa\lambda/\log L\; .
$$
Denote the resulting retained polynomials by $A_j^*,B_j^*$ with cutoff dependence understood. The stars designate fitted representatives in this note. The retained observation is
$$
        Z^*_{j,K}=\sum_i p_{m,i}\,
               A_j^*(ae_0) B_j^*((a+t_i)e_0)\; .
 \tag{2}
$$
The two polynomials have fixed stencils and the same numerical columns in every translate. The sum uses $O(j)$ alternatives. By (1)–(2) of the replacement proposition,
$$
 \begin{aligned}
 \sum_i |p_{m,i}|\,\|A_j^*\|_\infty\|B_j^*\|_\infty
           &\leq C_{\lambda,P} L^{\beta j}\;,\\
 \limsup_{K\to\infty}
  \|[Z_{m,K}]-[\widehat Z^*_{j,K}]\|_{*,K,T}
           &\leq C_{T,\lambda,P} L^{-P_0 j}\;,\\
 \beta&=p_A+p_B+\kappa\lambda/\log L\; .
 \end{aligned}
 \tag{3}
$$
Here the hat is expectation through the kernels conditional on the original field. It is taken on each product, using the joint law. The absolute coefficient sum is paid by increasing $P$ before the grid is taken fine. The larger feedback stencil depends on that choice. It need not be increased with $j$.

The comparison to the original witness uses the **physical** norm. For any fixed large $n,j,T$ in the permitted geometry,
$$
  \limsup_{K\to\infty}
   \|[Z_{n,K}]-[\widehat Z^*_{j,K}]\|_{*,K,T}
             \leq C(1/n+1/m(j))+C_{T,\lambda,P} L^{-P_0 j}\; .
 \tag{4}
$$
Indeed insert the microscopic sum with parameter $m(j)$ and use [the uniform period estimate (2)](OPE_RG_EXTERIOR_TEST.md#1-a-quantitative-estimate-independent-of-the-period). The first constant is independent of $T$. For the term with $C_{T,\lambda,P}$ keep $T$ fixed while $j$ increases. In particular one can use $j=j(n)$ increasing as slowly as desired, subject to the exterior construction. The original calculation stops at this $j$ before pairing. The replacement with the much shorter sum $m(j)$ is justified by (4), not by running the original $n$ alternatives as if they had spacing $1/j$.

For the Chebyshev test with two nonconstant labels, [the real cost calculation](OPE_RG_SIGNED_MEAN.md#5-the-coefficient-loss-is-realised-in-the-chebyshev-observation) gives its exact mean absolute exponent. [The optimised times](OPE_RG_OPTIMAL_COST.md) give a different construction at lower coefficient cost.

## 2. The joint conditional response

For a bounded exterior test $Y$ on the retained field, use the reflection norm and admissible support of [the exterior note, Section 2](OPE_RG_EXTERIOR_TEST.md#2-the-exterior-test-at-a-retained-grid). Let $S_{j,i}$ be the union of the two fixed stencils in the $i$th term of (2). Define
$$
        D_{j,i}(Y)=\left\|\mathbb E\big((\Theta Y)(V_j)
                                  \mid V_j|_{S_{j,i}}\big)\right\|_\infty\; .
$$
The conditioning is on the actual joint link marginal. No conditional independence of the two positive-side patches is being used. The positive and reflected regions have disjoint backward dependence, so by (3)
$$
 \begin{aligned}
 |\langle\widehat Y,\widehat Z^*_{j,K}\rangle_*|
   &=\left|\mathbb E\big((\Theta Y)(V_j) Z^*_{j,K}(V_j)\big)\right|\\
   &\leq C_{\lambda,P} L^{\beta j}\max_i D_{j,i}(Y)\; .
 \end{aligned}
 \tag{5}
$$
One uses the ordinary conditional expectation identity for each $i$ before the triangle inequality. It is the norm of the conditional **mean** of the signed exterior observation that occurs here.

**Consequence.** Suppose $\Delta=\|(1-P_{\rm sing})Z\|>0$, where $P_{\rm sing}$ projects onto the closed ordinary single-field span. Then the detecting sequence of [the conditional witness theorem](OPE_RG_CONDITIONAL_WITNESS.md#2-conditional-invisibility-to-all-powers) can be chosen so that the following two conclusions hold along the same diagonal.

1. For each fixed $0<\alpha\leq1$, $A_0<\infty$, number of links $M_0$ and power $p$, the conditional means of $\Theta Y$ given any set of up to $M_0$ retained links within distance $A_0s_j^\alpha$ of $ae_0$ are $o(s_j^p)$ in essential supremum, uniformly in the set.
2. For each prescribed $\lambda>0$, with fixed stencils as above, there is a constant $c_\lambda>0$ such that eventually on the windows (1)
$$
                        \max_i D_{j,i}(Y)\geq c_\lambda s_j^\beta
 \tag{6}
$$
The exponent $\beta$ in (3) is finite. We may impose this simultaneously for any fixed countable set of $\lambda$'s. In particular the ratio of the upper end of the window to $1/j$ may be made arbitrarily small by separate fixed choices of $\lambda$.

**Proof.** For the first conclusion use [the separated-patch estimate](OPE_RG_SEPARATED_PATCHES.md#5-quantifiers-and-the-signed-witness) in the diagonal construction. For the second include (4) for the first finitely many values of $\lambda$ at each stage, with accuracy tending to zero for each fixed choice. This is legitimate since one takes $T$, then $n$ and its $j(n)$, then a sufficiently late $K$. All these choices are made before selecting the unit test in the projected residual direction. Equations (4) and (5) and the unit norm show that the left side of (5) tends to $\Delta$ for each fixed $\lambda$. This proves (6). $\square$

It is possible to demand the **two-sided** part of the conditional response. For the two patches $S_1,S_2$ at the selected placement, subtract the two individual conditional means from the joint conditional mean and add the unconditioned mean. The single-patch bounds at $S_2$ require some care because $S_2$ is moving away from the centre in grid units. The argument below supplies them.

## 3. Suppressing the response on each moving patch separately

We give the strengthened diagonal explicitly. Besides removing a possible contribution from the second patch alone, this fixes which volume estimates are needed for varying positions.

Let $\xi=(1-P_{\rm sing})Z/\Delta$. Every ordinary label at any positive-time position pairs to zero with $\xi$, by [the single-field translation theorem](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail). For each $j$ let $E_j$ be a prescribed finite set of $s_j$-vertices within $o(1)$ of $ae_0$, containing the centre and all second centres in the desired windows. One may take every vertex within radius $j^{-1/2}$, which eventually includes those of any fixed $\lambda$. Let $V_{j,D}$ be the span of the single labels through $D$ at those positions in the limiting space.

At a diagonal stage $l$ use the first $l$ windows and impose $m_0'\leq l$ links in a region of radius $l s_j^{1/l}$ about **any one** centre in $E_j$. Here $m_0'$ is a link count, not the block exponent. Take $\sigma=2l+1$ in [the separated-patch estimate](OPE_RG_SEPARATED_PATCHES.md#1-estimate) and the resulting finite $D_l$, increasing it if needed to include the preceding weights. The [uniform period argument](OPE_RG_UNIFORM_PATCHES.md) allows the following choices.

* First take $j$ large enough that the approximation errors for the unit-mean patch trials are at most $s_j^{2l}$ in cutoff upper limit, uniformly in the allowed periods. Make the second errors in (3) small for all the chosen windows. Take the original $n$ so large that $j\leq q(n)$, with $n$ a power of $L$ and the first errors in (4) small. One can take $n$ of order $L^{2j}$ here. The original and replacement gap parameters are different.
* For this fixed $j$ the set of ordinary trial readings at $E_j$ is finite. Use any finite basis for their limiting span. For clarity, a linearly dependent list at the limit need not have a uniformly bounded inverse at finite cutoff. We can avoid **all** such inversions as follows. For the patch matching of [equation (6)](OPE_RG_SEPARATED_PATCHES.md#4-comparing-on-the-cover-and-matching-at-the-last-join), at fixed $j,l$ the sum of the absolute coefficients of the matched single in the prescribed physical column is bounded by a finite $B_{j,l}$ independent of $T$ and sufficiently late $K$. Indeed the normalised incoming bound is uniform over the unit-mean ball. Only finitely many steps remain between $q$ and $f$. The inverse from matched end readings to the microscopic physical column is bounded for fixed $f,D_l$ by [P, lines 1393–1397](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1393) and [the simultaneous basis comparison](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1996). Translation and reflection of a fixed stencil do not change this coefficient estimate. One can use a maximum over the finitely many positions and sets. No inverse for the span of displaced fields is involved.
* Choose a finite positive-half polynomial list combination $R$ within $\epsilon$ of $\xi$ in the limiting Hilbert space. This is possible since $Z$ and its projection belong to the polynomial cyclic space. Use $\epsilon$ so small that $\epsilon(1+B_{j,l})$ times the largest norm of the finitely many individual fields being tested is at most $s_j^{2l}$, increasing that largest norm to at least one. Also require $\epsilon=o(1)$ along the diagonal. All these choices are made **after** fixing the placements. At this fixed stage take the period sufficiently large in the chosen sequence and then $K$ sufficiently late that all individual pairings with $R_K$, its norm and its pairing with $Z_{n,K}$ are as close as required to their physical limits. These are finite Gram data, even when $n$ is large. In particular the single-field pairings can be kept within $s_j^{2l}/(1+B_{j,l})$ of their limiting values. The signed pairing tends to $\Delta$ since $\|Z_{n,\infty}-Z\|=O(1/n)$. Include the first $l$ fixed Gram and approximation requirements in [the definition of admissibility](OPE_RG_CONDITIONAL_WITNESS.md#2-conditional-invisibility-to-all-powers) at the same time, using (4) and the single-label replacement to bound the norm lost under the test projection.
* For every retained unit-mean trial on the allowed sets, subtract its matched single. By the two preceding estimates and $\|R_K\|_*=1+o(1)$ the pairing of its pullback with $R_K$ is at most $C s_j^{2l}$ with an absolute $C$. Project $R_K$ orthogonally onto the closed subspace of admissible retained test vectors of [the exterior calculation](OPE_RG_EXTERIOR_TEST.md#2-the-exterior-test-at-a-retained-grid). Every trial pullback lies in this subspace, so each of these pairings is unchanged. The projection also preserves the pairing with (2). It changes the pairing with $Z_{n,K}$ by $o(1)$ by (4). For an actual bounded gauge invariant test $Y$ approximate this projection by a pullback, with norm at most $1+o(1)$, then normalise down to at most one. Approximate sufficiently closely that the cost in the unit-mean estimates is at most $s_j^{2l}$. At each fixed stage the uniform reflection bound of that ball is finite by the one-step chord density bound and finite link count. Gauge averaging is contractive and preserves the pairings.

The $L^1$ duality of [the conditional witness proof](OPE_RG_CONDITIONAL_WITNESS.md#2-conditional-invisibility-to-all-powers) now proves smallness to every fixed power on both patches **individually**, and on all the stated subregions at every centre in $E_j$. This proof avoids using a fixed-order Taylor translation with an error $j^{-D}$ where an error $L^{-p j}$ was required.

Write $u_S=\mathbb E((\Theta Y)(V_j)\mid V_j|_S)$ and $u_\varnothing=\mathbb E((\Theta Y)(V_j))$. At the index supplied by (6) one therefore has
$$
        \|u_{S_1\cup S_2}-u_{S_1}-u_{S_2}+u_\varnothing\|_\infty
                                     \geq (c_\lambda/2)s_j^\beta
 \tag{7}
$$
for sufficiently late stages. We subtracted functions of the indicated variables. The expression in (7) is not asserted to be an orthogonal decomposition for dependent patches.

## 4. An equivalent signed test entirely on the retained grid

For each fixed $\lambda$ let $Z^*_{j,K}$ be (2). The following condition is equivalent to $\Delta>0$. There exist retained tests of norm at most one along a diagonal on which the ordinary finite Gram limits, their retained comparisons and (4) hold, with conditional means on every fixed patch at $ae_0$ smaller than every mesh power and with
$$
               \liminf\left|\mathbb E\big((\Theta Y)(V_j)
                                              Z^*_{j,K}(V_j)\big)\right|>0\; .
 \tag{8}
$$
Necessity follows from the construction above. For sufficiency use (4) to replace $Z^*_{j,K}$ in the pairing by $Z_{n,K}$. A fixed finite ordinary trial has a retained representative of fixed stencil and at most a fixed power in its mean absolute norm by [P's auxiliary comparison](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1399). Its pairing vanishes by the conditional estimate. Taking the ordinary Gram limits and then approximating the closed projection gives a lower bound on $\Delta$ equal to at least the lower limit in (8).

The result changes the question about observations on boxes at fixed physical separation to one about $O(j)$ **specified** pair observations at separations comparable to $1/j$. Their coefficients and amplitudes have only a fixed power cost on the retained grid. By (5) it would suffice to rule out (6), or to prove cancellation of their signed sum (8) for every fixed pair and test. The proof shows that (7) is necessary. It proves sufficiency only for the signed condition (8) together with the stated vanishing tests. The [power-distance bound](OPE_RG_SEPARATED_PATCHES.md) does not yet reach the windows (1).
