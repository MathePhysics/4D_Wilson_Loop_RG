# Conditional responses on separated patches within a shrinking region

The fixed-patch argument extends to a fixed number of links whose **diameter in grid units can grow exponentially in the grid index**. We are interested in two patches, but the proof works for any fixed finite number of links. A function of their union need not factor. Their conditional distribution need not be a product.

## 1. Estimate

Use $s_j=L^{-j}$, ordinary block $M=L^{m_0}$ and a native point $x=ae_0$ strictly in the positive half. Choose $0<\alpha\leq1$, $A<\infty$, a positive integer $m$ and $p\geq0$. At grid $j$ choose any set $S$ of at most $m$ links within distance $A s_j^\alpha$ of $x$. Link locations can depend on $j$. Take a gauge invariant function $F$ of these links with $\mathbb E|F|\leq s_j^{-p}$ in their actual joint law. On the microscopic grid $j=K$ use $\widehat F=F$. On a retained grid use $\widehat F(U)=\mathbb E(F(V_j)\mid U)$ under the straight kernels of P. The kernel enlargement $O_M(s_j(1+\log(2+j))^2)$ stays inside the positive half for sufficiently large $j$.

**Proposition.** For each fixed $\sigma>0$ there is a finite $D$ independent of the chosen set and function, of $j,K$ and of the period, such that
$$
 \sup_{S,F}\operatorname{dist}_{*,K,T}
                  (\widehat F,\mathcal V_{D,K,T}(x))
                      \leq C_{T,m,A,p,\alpha,\sigma}s_j^\sigma\; .
 \tag{1}
$$
The order of limits is that of [the fixed-patch proposition](OPE_RG_FIXED_PATCH.md#1-the-assertion). On a retained grid first take late cutoffs at that grid. The estimate uses the ordinary single-field span at the **one** point $x$.

It follows that, for an invariant vector $R$ of reflection norm at most one orthogonal to that ordinary span, the corresponding conditional estimate is
$$
 \sup_S \|\mathbb E(\Theta R\mid V_j|_S)\|_\infty
                   \leq C_{T,m,A,\alpha,\sigma}s_j^\sigma\; .
 \tag{2}
$$
Use $p=0$ in choosing $D$. For the microscopic version replace $V_j$ by $U$. In (2) invariance refers to site gauge transformations. Reflection and conditioning are on the actual joint law. In particular this tests a simultaneous specification of two patches, including those separated by order $s_j^{\alpha-1}$ bonds.

## 2. Removing the dependence on the positions from the initial bound

The conditional density argument of [the fixed-patch proof, Section 2](OPE_RG_FIXED_PATCH.md#2-eliminating-arbitrary-dependence-on-the-local-links) depends on the number of links. Its constant is independent of their distances. On original links at most $6m$ unoriented plaquettes touch the set. Keep every such plaquette once in the conditional action. On retained links the last chord density contains at most $m$ factors conditional on the preceding field and seeds. In both cases the exponent has size $O_m(1+j)$, degree bounded independently of $j$, and the Haar comparison for the whole union is the same. Only the union and its **reflection** must be separated in the microscopic conditional argument. They are, since the radius tends to zero.

Choose the Haar projection degree $N=O_{m,p,\sigma}(1+j)$ as in equation (5) there to leave an error $O(s_j^{\sigma+1})$ in reflection norm. To estimate the projection, partition the patch into connected components of the unoriented link graph, joining links when they share a vertex. Distinct components have disjoint site gauge groups. Each component has diameter at most $m$. In the product of the component Haar spaces use orthonormal bases of invariant polynomials through degree $N$ on each component. The projected function belongs to the tensor product of these finite spaces. Indeed it belongs to the product of the unrestricted polynomial spaces, and projecting to the invariants is the product of the separate gauge averages. This is true also for a function coupling several traces.

The total number of basis products is bounded by a polynomial in $1+N$ at fixed $m$. Each coefficient is at most a polynomial in $1+N$ times $\|F\|_{1,{\rm Haar}}$. This follows by integrating the product evaluation vectors against $F$ as in (3) of the fixed-patch note. Each component basis function has chart norm at most a polynomial in $1+N$ times $e^{C_m N}$. Assign an owner within that component. Thus, for a finite $B$ independent of the positions, we have a decomposition of the projected observable with
$$
      \sum_\lambda |c_\lambda|
                   \prod_{\nu=1}^{m_\lambda}\|F_{\lambda,\nu}\|_{\rm in}
                       \leq C L^{Bj}\;,\qquad m_\lambda\leq m\; .
 \tag{3}
$$
The norm is the sum at its component root with the weak input weights of I and P. The estimates in (3) apply **before** adding any paths between the disconnected components. A single connected support at the original grid would incur an uncontrolled exponential in $s_j^{\alpha-1}$.

## 3. Blocking unseparated scalar slots

We spell out a crude propagation estimate which does not need any inverse between physical weights. Choose the coarsest permissible alignment up to a bounded adjustment, with an index $q$ on the common progression such that $q=\alpha j+O_{A,M}(1)$ and $q\leq j$. In the microscopic case make room for the combined initial block. For $\alpha=1$ take $q$ a bounded number of steps below the start if needed. The whole diagram at $q$ is in a bounded number of cells. At every intermediate grid carry its different labels on separate square-zero slots, even when several owners fall in the same cell. Keep all coefficients of subsets in the logarithm. Do no marked changes of section and no marked noise adjustments before $q$.

For a fixed set of $l\leq2m$ scalar slots let the unit of slot $i$ be $u_i>0$ and normalise the row for $J$ by $\prod_{i\in J}u_i$. Say the logarithm is bounded when the normalised nonempty rows are in a fixed small weak input ball. An owner is retained in every support, and joint rows retain paths between the owners. Then there is $R_m$ independent of distances and step with the following property. Increasing all units to $R_m u_i$ after a step again gives a bounded logarithm.

Indeed at most $2m$ slots can occur at any owner. The sum at a specified slot bounds its incidence at the weaker exponent, and a bounded multiplicity is the hypothesis in [P, lines 643–658](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L643). For the ordinary zero-displacement image of a connected support of size $v$, the doubled traversal gives $C(1+v/M)$ blocks and the power in [I, lines 3121–3127](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3121) costs at most $C_M e^{kv/4}$ out of the input $e^{kv}$. The bounded joins between the projected owners and their rounded positions cost a constant per slot. For the remaining integrated logarithm use [P, lines 660–666](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L660) with the slot units fixed during the step. It gives a bounded sum even without using the small factor on a new connection. The ratio of the two units then supplies $R_m^{-|J|}$ on each nonempty row. Scalar compensation on failure labels uses the enlarged price of [I, lines 3190–3201](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3190). Choosing the input exponent strictly inside the weak stored exponent and using the fixed enlarged output rate permits iteration with the same stored rate, as in [the comparison of rates](OPE_PERIOD_COMPARISON.md#1-the-comparison-to-prove). This proves the assertion. The same proof by variation of a normalised old row gives a bounded Lipschitz constant in these units. This is a statement about the indexed sums before extraction.

Initial units can be taken proportional to the separate incoming norms, omitting zero terms. One can first prove the estimate on a single product and apply the coefficient sum of (3) at the end. There are $O(j)$ steps, so the extra cost is at most $R_m^{2m O(j)}$, a fixed power of $s_j^{-1}$. The proof permits one selected group on each side of the mirror. There is no requirement that two components on the same side be separated by the support of an equation control. None is made on that part of the trajectory.

## 4. Comparing on the cover and matching at the last join

At $d$ steps above $q$ the diameter is $O_{A,M}(M^d)$ in cells, while the period and the distance to the other half are at least $c L^q M^d$ for fixed physical margins. This ratio is the reason the comparison below is harmless even when the two components within a half are far apart in grid units.

For one half compare its full marked logarithm with projection from the cover in the weak rate of Section 3. A short determining set through a labelled occurrence lifts uniquely when its size is below a fixed small fraction of the period. Use a common lift of the component locations and retain all the paths to any other labels of the same row. As the diameter divided by the period tends to zero, a different lift of any endpoint requires a long determining set. The spare exponent bounds the discarded sums. The scalar finite correction enters through the bounded mixed variation. These are the lifting and variation operations of [P, lines 791–804](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L791) and [the full-pattern comparison](OPE_RG_FUSION.md#4-comparison-with-the-cover-before-and-after-the-join), here with no open path packing. In the normalised units the discrepancy satisfies
$$
               E_d\leq C E_{d+1}+C e^{-c L^q M^d}\; .
 \tag{4}
$$
For a row meeting both halves distinguish an inherited connecting row by the variation estimate of Section 3. In its absence a new connection must arise in a connected logarithmic collection or through attachments at a common failure label. In either case the determining union joins the two groups. This gives (4) also for the connecting rows, without assigning the mirror distance to a connection **within** one group. The initial isolated product has no connecting row. Summing the recurrence gives $E_0\leq C e^{-c' L^q}$.

At $q$ select each whole group. If $F_J$ are its logarithmic rows, the single coefficient of the selected group $G$ is
$$
               H_G=\sum_{\pi\in{\rm Part}(G)}
                                   \prod_{J\in\pi} F_J\; .
 \tag{5}
$$
The products are in the disjoint failure algebra. Join each owner to the centre with paths of bounded length here. The mixed logarithmic coefficient of the two groups subtracts the product of (5) in the two halves. This leaves precisely the partitions with a connecting block. Apply [the regrouping estimate](OPE_REGROUPING.md#2-norm-of-the-regrouping) to (5) and the difference of the two versions in (4). The number of partitions is bounded at fixed $m$. The weak rates for the scalar slots are chosen with the finite extra reserves for this one change, before starting the iteration. The resulting ordinary total on a passing array is the selected invariant ratio with all failure-free factors included. Put it at level zero in the ladder of P and keep the mandatory part. No such ratio is used on a failure.

After (3), all the early costs, and the final sum over products, the isolated cover mark has bound $U=C L^{B'j}$, where $B'$ can be fixed **before** choosing $D$. The errors in this unit or the corresponding two-group unit are exponentially small in $L^q$. This uses the same straight scalar history and weak rates for all weights. Only the later, fixed-dimensional feedback, fold constants and choices of end grid may depend on $D$. If a larger fixed constant is needed at the conversion to the ladder at that weight, it multiplies $U$ and does not change $B'$.

Use the isolated section of [P, lines 1093–1111](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1093) with $a_1=M^{-D-1/4}$, $b_1=M^{D+1/8}$ and fixed end $f$. Match its end reading by a microscopic column at $x$. Let $k=(q-f)/m_0$. In the notation of [the fixed-patch matching](OPE_RG_FIXED_PATCH.md#3-matching-the-whole-analytic-row-at-fixed-weight), the transverse error at step $i$ costs at most $C U a_1^i$. The physical difference at $i$ is the backward sum from zero terminal difference, bounded by $C U a_1^i b_1/(1-a_1 b_1)$. In particular the matching column itself costs $C U$ at $q$. This last fact is needed to estimate its different history before $q$.

For clarity, in the two reflected copies one may choose the original selected group or that single column independently. For an original selection the early slots are propagated as in Section 3. For a single column the earlier inverse growth is bounded by $b_1^d$ in $d$ steps, by the microscopic section. In a mixed choice use the same raw weak estimate for entries connecting the two groups. On the single side include its fixed linear controls, with the cover choices frozen in the quotient. Their costs in grid units are fixed at this $D$. The sole retained functions introduced later lie in the opposite half, so the earlier differentiated links miss their dependence sets. The same-step controls are disjoint. Consequently the latest-noise identity applies in every selection, including after changing the marked rules at $q$. Formula (4) still holds with fixed changed constants and the earlier exponential growth in steps dominated by its distance factor. Reflections of the selected columns can use the reflected choice of controls.

At the join take the signed difference in each square-zero variable. In the terminal units $t=U a_1^k$, the pre-existing errors cost at worst $C\exp(C_D(1+j)-c_D L^q)$, which tends to zero because $\alpha>0$. The intervening single bounds fit $C R^d t$ at $d$ steps above $f$ for $R$ sufficiently large. New multiple rows and period discrepancies from $q$ to $f$ are now those of [P, lines 1121–1131](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1121) with two separated sources. The terminal counts are fixed, and the original scalar denominator is retained. The square root of the resulting Gram bound is at most
$$
        C_{T,D} U a_1^k\leq C'_{T,D}
                      L^{(B'-\alpha(D+1/4))j}\; .
 \tag{6}
$$
Choose $D$ with $\alpha(D+1/4)>B'+\sigma$. Include the initial projection error. This proves (1). For (2), apply (1) with $p=0$ to the unit ball in the actual marginal $L^1$. The disjoint-support identity converts its pairing with $R$ to integration against the conditional expectation. Gauge averaging of the trials preserves the integral. Duality gives the asserted essential supremum. $\square$

## 5. Quantifiers and the signed witness

At every stage of [the conditional witness construction](OPE_RG_CONDITIONAL_WITNESS.md#2-conditional-invisibility-to-all-powers) replace the fixed-box estimate by (1). At stage $l$ use $m=l$, $\alpha=1/l$, $A=l$, $p=0$, $\sigma=l+1$, and include the resulting finite weight in the orthogonality requirement. The estimates are uniform over all placements of the at most $l$ links. At fixed finite parameters the approximation by bounded exterior tests can be made uniform for those sets as well. Indeed (4) of the fixed-patch proof bounds the pullback of every unit-mean trial by $e^{C_l(1+j)}$ at that grid. One can also use finiteness of the number of such sets. Thus if the signed deficit is positive there is a common diagonal of normalised detecting tests on which (2) is smaller than every fixed power for **all** fixed $m,A,\alpha>0$ in the stated ranges.

There is an important restriction. If the physical diameter is $1/j$, the last join used here has $q=\log_L j+O(1)$. Then $L^{B'j}a_1^k$ in (6) has only a fixed inverse power of $j$ to offset the exponential in $j$. Increasing $D$ as though its initial threshold and the cost of its controls stayed fixed would be unjustified. A [separate estimate for the logarithmic distance](OPE_RG_LOG_DISTANCE.md) identifies the significance of this remaining range.
