# Consequences of a tie for histories in a spatial half

[Magnetic comparison](FIXED_VOLUME_FLUX_ENERGIES.md) · [Trivial-sector test](FIXED_VOLUME_TRIVIAL_VACUUM.md)

**Main result of this draft.** Count disjoint positive ground components according to the states they give on the local algebra defined in Section 5. For every such state $\alpha$ the count in flux $m$ is at most its count at zero flux. In particular all locally distinguishable vacua occur at zero flux. The proof works in one transfer limit and does not assume a common spectrum across cutoffs. It uses only bounded classical insertions in time intervals, their limiting operators and the stated norm approximation for the Wilson application. It does not extend the conditional independence argument to arbitrary quantum operations on a time face.

Use the common extraction, spatial cut and notation of (E3)–(E6). Write $a,b$ now for the entire histories on the two sides of the spatial cut, in reflected coordinates. Write $q$ for the links in its two fixed planes, also throughout the history. The magnetic label $(u,v)$ is still evaluated at a single distinguished time face. Thus $u$ consists of the two fluxes involving the cut direction, and $v$ is the remaining one.

## 1. Uniformity over measurements on the whole half

In the cyclic contraction of $2l$ half-period kernels, the joint law of the histories conditional on $q$ is a product of two identical laws. Draw a third history $c$ with that conditional law. Use

$$
 f(a,c)=1_{\{v(a,c)=w\}}\chi(u(a,c)).
$$

The labels in this formula read just the distinguished slice of each half. The error from a failed triple in (E3) is bounded by $\delta_K\to0$ uniformly in $l$ by (E2) and (M4). Define the probabilities $p_{l,K}(u,w)$ in this contraction and their transverse Fourier transform $\widehat p_{l,K}(\chi,w)$ with character $\chi$. For **any** $h(q,a)$ of modulus at most one,

$$
\begin{aligned}
 \left|\mathbb E\,h(q,a)1_{\{v=w\}}\chi(u)\right|
 &\le \left|\mathbb E\,h(q,a)f(a,c)\overline{f(b,c)}\right|+2\delta_K\\
 &\le \sqrt{\operatorname{Re}\widehat p_{l,K}(\chi,w)+2\delta_K}
                         +2\delta_K .
\end{aligned}
$$

Indeed condition on $q,c$ and integrate $b$. For the squared norm of its conditional mean use the same identity with $h=1$. No bound depends on the duration, microscopic complexity or number of observations in $h$.

Put $r=|\Gamma|^2$. Inverting and using Cauchy–Schwarz on the $r$ characters gives, for $u_*\ne0$,

$$
 \sup_{|h|\le1}
 \left|\mathbb E\,h(q,a)
     (1_{\{m=(0,w)\}}-1_{\{m=(u_*,w)\}})\right|
 \le \sqrt{2\big(p_{l,K}(0,w)-p_{l,K}(u_*,w)+2\delta_K\big)}
       +4\delta_K .
 \tag{1}
$$

Use $|1-\chi(u_*)|^2=2(1-\operatorname{Re}\chi(u_*))$ and the average of $\chi(u_*)$ over characters equal to zero. In the iterated limits, first $K$ and then $l$, the right side tends to $\sqrt{2(g_{(0,w)}-g_{(u_*,w)})/g}$. In particular a tie of positive ground multiplicities forces agreement in total variation on the whole spatial half history, with the sector read on the distinguished slice. The statement with unnormalised sector indicators avoids conditioning on a zero-probability sector.

There is an improvement in the tied case. Write $m_1=(0,w)$, $m_2=(u_*,w)$ and $P$ for the full ground projection. At fixed $l$ the limit of the difference of probabilities on the right is at most

$$
   \frac{\operatorname{Tr}((1-P)T(lR))}{\operatorname{Tr} T(lR)}
      \le g^{-1} F(R)e^{-m_R(l-1)R}.
$$

Thus the upper limit of the left side is $O(e^{-m_R(l-1)R/2})$. These are estimates for powers of the fixed kernel. As in (E2) their cyclic contraction is equivalent to a longer time period. The argument takes no spatial volume limit.

## 2. Passing to the ground cluster

Suppose $g_{m_1}=g_{m_2}>0$. Let $P_{*,K}$ project onto the first $g$ energy vectors, and set

$$
 D_K=P_{*,K}(P_{m_1,K}-P_{m_2,K})P_{*,K}.
$$

Its trace norm is at most $g$. Write $T_K^0(t)$ for the vacuum-normalised transfer, using spectral powers with zero on the null space at positive times. For fixed $k$ let $A_{j,K}$ be interval kernels of bounded measurable tests of modulus at most one, in vacuum units. Their temporal widths have bounded physical size, each spatial support projects to an arc in the cut direction of length at most $a<R/2$, and there is no restriction on the other spatial directions. In particular one may take multiplication on a single face. By positive kernel domination their norms are at most one. Place them in time order with gaps $s_1,\ldots,s_{k-1}>0$ and put

$$
  W_K=A_{1,K}T_K^0(s_1)A_{2,K}\cdots T_K^0(s_{k-1})A_{k,K}.
$$

If all their supports fit together in the same spatial half, then

$$
                 \operatorname{Tr}(D_K W_K)\longrightarrow0 .
                 \tag{2}
$$

To see this place the distinguished flux face halfway through the unused time in (1). There are now two exterior empty intervals of lengths $b_-,b_+$ with $b_\pm=lR/2-O(1)$, up to lattice rounding. The left pairing in (1) is the trace of $W_K$ against

$$
 \frac{T_K^0(b_-)(P_{m_1,K}-P_{m_2,K})T_K^0(b_+)}{F_K(lR)} .
$$

As $K$ tends along the extraction and then $l\to\infty$, this matrix differs from $D_K/g$ by a quantity tending to zero in trace norm. On the cluster the heat factors converge to one for fixed $l$. Off the cluster the uniform trace tail at $R$ and the lower bound $E_{g,K}\ge m_R/2$ control each exterior remainder. This proves (2) uniformly for the stated tests. Lattice rounding of fixed positive gaps can be removed in operator norm by the uniform bound on $E e^{-sE}$ away from $s=0$.

## 3. Independent spatial translations

**Claim.** Equation (2) holds for arbitrary placements of the individual arcs, with the same strictly positive time gaps. In particular the union of the arcs may wrap around the spatial circle. No bound on the momenta is needed.

**First isolate energy clusters.** In each gap one may replace $T_K^0(s)$ in (2) by a projection onto any fixed cluster of energies with a common finite limit, including all its multiplicity. Indeed this projection is a fixed continuous function of $T_K^0(R/2)$ for late $K$, chosen to be one around the desired positive eigenvalue and zero around the rest of the limiting spectrum and at zero. Compact convergence of the ordered heat spectra guarantees this separation. Approximate the function uniformly by polynomials with zero constant term. Each monomial corresponds to a fixed strictly positive gap for which (2) holds. The error in the trace is bounded by $g$ times the error in the product in operator norm. Approximate all gaps this way. Thus (2) holds with any prescribed finite tuple of cluster projections in place of the gaps.

**Then propagate translations.** Put $n=R/h_K$. Translate each test by an independent integer $x_j$ modulo $n$ in the cut direction. With the projections in place, the trace as a function of $x_j$ alone is a sum of at most $D$ characters of $\mathbb Z/n$, for a fixed $D$ independent of $K$. Indeed the two adjacent cluster spaces reduce translations and have bounded dimensions. In simultaneous translation bases the entry of the translated matrix has the character of the difference of its two momenta. At the ends use $P_{*,K}$ on both sides of the outside matrix $D_K$. Take $D$ at least the largest product of adjacent dimensions. This reasoning does not presume convergence of the translation characters.

Fix one spatial half. The allowed translations of each test into it contain a run of at least $\alpha n$ consecutive integers for fixed $\alpha>0$, since $a<R/2$. Equation (2) with projections gives $o(1)$ on the product of these runs, uniformly. The following elementary estimate propagates this bound.

For a sum $f$ of at most $D$ characters set $d=\lfloor\alpha n/(2D)\rfloor$. On any progression of step $d$, the values satisfy a monic recurrence with polynomial $\prod_\lambda(z-\lambda)$ where $\lambda$ runs over the character values at $d$. The coefficient absolute sum is at most $2^D$. Translate the start of the known run to zero. Every integer $x\in[0,n)$ has the form $r+jd$ with $0\le r<d$ and $j\le 4D/\alpha$ at late cutoffs. The first $D$ terms in this progression are inside the known run. Iterating a bounded number of times gives

$$
          \max_x |f(x)|
     \le (2^D)^{\lceil4D/\alpha\rceil}\max_{\rm run}|f|.
$$

Repeated frequencies are harmless and the step need not be invertible modulo $n$. Apply this estimate successively in each independent variable. The finite cluster trace tends to zero uniformly on the full product of circles.

**Finally restore the heat gaps.** At fixed energy cutoff $M$ off the limiting spectrum, the heat below $M$ differs by $o(1)$ in operator norm from the finite sum of cluster projections weighted by their limiting heat eigenvalues. The omitted operator norm is at most $e^{-sM}$. First send $K$ to infinity at fixed $M$, then $M$ to infinity. This order keeps the possibly large recurrence constant off the heat tail. It proves the claim.

## 4. Joint decision rules

The same conclusion holds in total variation for the **joint** signed measure on all $k$ recorded configurations in the time intervals. This is useful because the link counts in the separate records diverge. Approximation by a fixed number of products of bounded test functions is not available in general.

To define the measure, keep the indicated links in each time interval as outputs of the Wilson integrations and contract the ends against $D_K$. Its action on product tests is (2). Equivalently it is the difference of the sector-restricted measurements in Section 2, rescaled by $g$ in the iterated limit. The following two estimates justify this identification and the joint assertion.

1. In a cyclic contraction with each gap represented by a trace-class kernel $C_j$, including the exterior kernel, the total variation is at most $\prod_j\|C_j\|_1$. Expand each $C_j$ into singular vectors. For each term the measures on the individual outputs are a product of matrix-element measures. The variation of each factor is at most one for unit endpoint vectors by positive kernel domination with the empty time interval, including at a single face. Summing the singular coefficients gives the bound. In particular replacing the exterior kernel by $D_K/g$ as in Section 2 costs vanishing total variation, since the other positive heat gaps have bounded trace norms. The bound also controls truncation errors in each interior gap **before** any finite-rank comparison.
2. With a fixed tuple of cluster projections in the gaps the dimensions of the separate spans of matrix-element measures are bounded, say by $D$. In each such span choose an Auerbach basis for the total variation norm. Each coordinate functional is approximable on this finite-dimensional span by integration against functions of modulus at most one. Indeed the latter functionals are norming, convex and balanced, so their closure is the entire dual unit ball by separation. Expand the joint measure in the product of these bases. Every coefficient is bounded by the supremum of its pairings against product tests of modulus at most one, by approximating the coordinate functionals separately. There are at most $D^k$ coefficients and every basis product has variation one. Section 3 thus gives convergence to zero in total variation for this tuple.

For fixed $M$ sum the finitely many cluster terms with their heat weights, using convergence in trace norm on the finite blocks. Restore energies above $M$ by estimate 1 and the uniform trace tails. This proves the joint assertion. In particular no bounded classifier of a fixed number of such records has a surviving advantage between sectors with equal positive ground multiplicity.

## 5. The locally generated spectrum

Use bounded tests in time intervals of finite physical widths, each supported in a spatial box of side strictly less than $R/2$. Take a common extraction of all required matrix elements, including reflected adjoints and products separated by positive empty times. For any fixed countable family this is ordinary diagonal extraction. Equivalently use a common ultralimit for all bounded families. Write $\mathcal A$ for the unital operator algebra generated by the limiting interval operators, their adjoints and $T(s)$, allowing strong limits of bounded nets.

By [positive kernel domination](FIXED_VOLUME_VACUUM.md#4-which-observables-preserve-each-component), every element reduces each positive ground component. The flux projections act by multiplication in the time-face model. Indeed the joint coordinate law can include the finite label, and the compressed indicator is multiplication by its conditional probability given the coordinates. By (M5) this multiplication is a projection, so the conditional probability is zero or one almost everywhere. Since it commutes with $B$, it preserves the simple vacuum on each positive component. Each component therefore has a definite flux.

Taking the limit in (2) after Section 3 gives equality of the traces of the two ground blocks on $\mathcal A$. First use positive time gaps to identify products of weak limits, then take the gaps to zero by strong continuity. The statement extends by normality. In particular if $g_0=1$ and $m$ is tied for the ground energy, the two comparisons from $m$ to zero have equal multiplicities at every step. Their unit ground vectors satisfy

$$
        \langle u_m,A u_m\rangle=\langle u_0,A u_0\rangle
                           \qquad(A\in\mathcal A).
 \tag{3}
$$

Consequently $A u_0\mapsto A u_m$ extends to a unitary between the two cyclic spaces intertwining the heat and the local generators. Indeed all inner products agree by (3) applied to $A^*C$. Each level in the cyclic space of $u_0$ therefore occurs with at least $|H|^3$ times its cyclic multiplicity in the full transfer space, with $H$ from (E5). This applies to sufficiently small Wilson squares using the [fixed-cell approximation](FIXED_VOLUME_VACUUM.md#fixed-cell-size-in-the-bounded-approximation) with a cell strictly smaller than $R/2$. Moving their time margins gives the same compressed matrix elements up to the known heat factors. Thus the repeated spectrum includes arbitrarily high energies by [the square estimate](FIXED_VOLUME_GAP.md#how-far-up-the-spectrum-the-square-reaches).

## 6. Comparing vacua without assuming simplicity

Group the positive ground components by their vector states on $\mathcal A$. Call the resulting classes $\alpha$ and let $g_m^\alpha$ count the components of class $\alpha$ with flux $m$. We claim

$$
                       g_m^\alpha\le g_0^\alpha
                       \quad\text{for every }m,\alpha .
 \tag{4}
$$

Use the algebra of all the above local families with a common ultralimit, or close the countable family under the translations, reflections and finite selections in the proof. In particular include spatial translations varying with the cutoff. Use the same choice of energy bases throughout.

### Availability of the same ground measurements in a spatial half

The finite-dimensional algebra $\mathcal D=P\mathcal A P$ is diagonal in the disjoint positive ground basis. Here $P\in\mathcal A$ by functional calculus. Its minimal idempotents are the indicators of the classes $\alpha$, since two entries agree on every element precisely when the two vector states agree.

For a fixed coordinate cut, the linear span of compressed histories with all supports in the same open half equals $\mathcal D$. To prove this take a linear functional on the ground block annihilating that span. Represent it by a matrix on the finite ground space and use that matrix in place of $D_K$ in the translation argument of Section 3. The hypothesis for the projected gaps holds because any fixed positive heat gap can still be used inside the half. Uniformity over allowed translates follows by choosing a maximising tuple at each cutoff. To leave a fixed spatial margin, restrict the runs to a smaller common interior interval still longer than the finitely many widths in the word. The recurrence shows the functional annihilates the compressed word at arbitrary placements. Pass to zero gaps and then to the operator closure. In finite dimension the original span is closed, proving the assertion.

### Reflection on the compressed algebra

The spatial reflection acts by a unitary on each energy cluster since it commutes with the transfer. It acts by a permutation on the disjoint positive ground basis. Indeed the limit unitary preserves the positive cone by the coordinate proof of the [face representation](FIXED_VOLUME_VACUUM.md#1-a-positive-representation-without-a-choice-of-ground-state), applying the cutoff reflection to absolute values of finite energy combinations. It normalises $\mathcal A$ by reflection of the supporting boxes. Write $\sigma$ for the resulting permutation of classes.

For a bounded history $h$ in the first half let $h^\theta$ be its spatial reflection without conjugation. The conditional proof of Section 1 gives

$$
 \mathbb E\,[h\,\overline{h^\theta}\,1_{\{v=w\}}\chi(u)]
  =\mathbb E\left|\mathbb E[h(q,a) f(a,c)\mid q,c]\right|^2
                   +O(\|h\|_\infty^2\delta_K).
 \tag{5}
$$

For the unweighted version sum over $w$ and use $\chi=1$. Every diagonal list $(a_\alpha)$ of $\mathcal D$ is realised by a finite linear combination $h$ of bounded histories as above. Use strictly positive gaps and pad the histories to equal duration, which leaves the compression unchanged. In (5) replace $h$ by the average of $J$ translates of this history in disjoint time intervals with intervening empty lengths $s$. Take the cutoff limit at fixed $J,s,l$, then $l\to\infty$ with the flux face in the unused time, then $s\to\infty$ and finally $J\to\infty$. For distinct indices the limit inserts $P$ between the two histories and the outer projection $P_{(u,w)}P$ at the flux face. Coincident indices contribute at most $\|h\|_\infty^2/J$. The diagonal list for the conjugate reflection is $\overline{a_{\sigma(\alpha)}}$ since the ground vectors are real.

The unweighted limit gives

$$
             \sum_\alpha \bigg(\sum_m g_m^\alpha\bigg)
                         a_\alpha\overline{a_{\sigma(\alpha)}}\ge0.
$$

Since $\sigma$ is an involution, assigning $1,-1$ to the two members of a transposition and zero elsewhere would give a negative value. Thus every class is fixed by reflection. Use the weighted version with the indicator of one class to get

$$
                         \sum_u\chi(u)g^\alpha_{(u,w)}\ge0 .
$$

Fourier inversion and the other spatial cuts now give (4). All these uses of positivity involve bounded functions of the history. No assertion about absolute values of kernels with general operator insertions is needed.

**Consequence.** Every locally distinguishable vacuum state already has a representative at zero magnetic flux. In particular if all the trivial-flux ground vectors give the same state on $\mathcal A$, this holds across *all* the magnetic sectors. The reflection space generated by these observations from the ground mixture then has a simple vacuum, even if the full transfer has hidden multiplicity. The argument does not prove that the trivial-flux vectors give the same state.

The translation step matters here. It lets a single class be selected using histories inside whichever half is needed for the comparison. There is no assumption that a lone face event distinguishing different fluxes factors into local tests.

**Spectral counts by class.** Let $n_\alpha(E)$ be the dimension at energy $E$ in the cyclic space of one ground component in class $\alpha$. It is independent of the representative by the isometry in Section 5. Its range lies inside the corresponding positive component. Distinct components are orthogonal, whence

$$
 \dim 1_{\{E\}}(H)\mathcal H_m
       \ \ge\ \sum_\alpha g_m^\alpha n_\alpha(E).
$$

If $g_0^\alpha=1$, the proof of (E5) applied to the class gives a product $H_{12}^\alpha\times H_{13}^\alpha\times H_{23}^\alpha$ for the tied fluxes of this class. Here each $H_{ij}^\alpha$ is the subgroup on its own axis. No permutation symmetry of the class is required for the product, and the three subgroups need not have been shown equal. For $g_0=1$ there is only one class and the spatial permutations identify the three subgroups.

### Spatial translations, including odd grid shifts

The unweighted reflection argument fixes the classes also for a spatial reflection through the midpoints of links. Only the unweighted assertion is needed here. Keep the test strictly inside the half, as is possible in the translation proof. In the transfer perpendicular to the reflecting planes, the two crossing layers each contribute the positive one-step Wilson transfer $S$ on the transverse grid, by [the plaquette-kernel proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1078). Put the remaining half integral with the test into an operator $A$. The numerator of the reflected pairing is

$$
                  \operatorname{Tr}(A S A^* S)
                    =\|S^{1/2} A S^{1/2}\|_{\rm HS}^2\ge0 .
$$

The half weights of the endpoint spatial slices in this transfer are included in the usual way. The argument works on every finite cyclic contraction. The same time average as in (5) therefore fixes the classes under this second type of reflection too. All statements hold for planes chosen separately at each cutoff, on an extraction containing the corresponding translates. Any integer translation is the product of two such reflections, using a site and a midpoint for odd translations. Hence the class means are translation invariant, even under these varying shifts. In particular translations cannot explain two different **local states** in the trivial sector. This assertion does not exclude permutations within one class.
