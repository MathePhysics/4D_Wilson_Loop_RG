# A Criterion for a Separately Normalised Square at Fixed Physical Separations

We keep $u,\bar g$ and the observation points fixed in the infinite-volume functional of [the main note](RENORMALISED_POLYNOMIALS.md). We give a sufficient estimate for convergence at **all** orders, and a normalisation which rules out a zero field if the estimate holds. The estimate for that particular single-factor normalisation remains open. The [general theorem](POLYNOMIAL_ALL_INSERTIONS.md) uses a matrix of lower and equal-weight counterterms and does not assume this estimate. The [scaling calculation](POLYNOMIAL_SMALL_SQUARES.md) takes a different limit.

## 1. A Candidate and a Nonzero Reference Value

Take a spatial square of side $a_q$ parallel to the $(1,2)$-plane. Write $W_q$ for its divided character at level $q$, $B_q=W_q-\mathcal W(W_q)1$, and

$$
C_q(t)=\mathcal W(\overline{B_q}\,\tau_{te_0} B_q)\;,\qquad t>0\;.
$$

The bar conjugates the insertion, including its subtraction. By [I, `thm:nontrivial`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L890), $C_q(2a_q)>0$ for all large $q$. In fact $C_q(t)>0$ at every positive $t$ for these $q$. For $0<2\delta<\min(t,2a_q)$ put $v=[\tau_{\delta e_0}B_q]$. By reflection and the semigroup of I,

$$
C_q(t)=\langle v,e^{-(t-2\delta)H}v\rangle\;.
$$

The same representation at $2a_q$ shows $v\ne0$, and the spectral integrand is strictly positive. For the real part the same proof works since [Proposition 1](POLYNOMIAL_SMALL_SQUARES.md) gives the strictly positive limiting rescaled covariance $2d\,k(2)^2$ after multiplication of each centred real square by $-2\nu q/\kappa_\pi$. We henceforth use that real part and denote its covariance again by $C_q$.

At a fixed positive reference length $r_0$ the following prescription makes sense for each sufficiently large $q$,

$$
P_{I,q}(x)=-r_0^{-4}\frac{B_{I,q}(x)}{\sqrt{C_q(r_0)}}\;.
$$

Here the squares are placed with centre $x$ and $B_{I,q}$ is the centred real part. Conjugate symmetries are transported with the square. In terms of $H_{I,q}$ of the main note this is multiplication by $\kappa_\pi a_q^4/(2\nu q r_0^4\sqrt{C_q(r_0)})$, with the same centre convention. The resulting two-point value for a normal displacement $r_0$ is $r_0^{-8}$. It is a renormalisation condition on a probe. Its identification with a particular interacting local polynomial would additionally require control of mixing and of dependence on the probe. For instance a plane component may contain several irreducible rotation types. Normalising each component separately cannot by itself separate them.

**A diagnostic at two points.** The spectral formula defines a probability law $\rho_q$ on $[0,\infty)$ by weighting the spectral measure of $v$ by $e^{-(r_0-2\delta)E}/C_q(r_0)$, where $2\delta<r_0$. The semigroup relation between two positive offsets shows that this law is independent of $\delta$. Thus for every $s>-r_0$,

$$
\frac{C_q(r_0+s)}{C_q(r_0)}=\int_0^\infty e^{-sE}\,d\rho_q(E)\;.
$$

If for each $0<r<r_0$ the ratios $C_q(r)/C_q(r_0)$ are bounded uniformly in $q$, the laws have uniform exponential tails of every rate below $r_0$. A subsequence then gives a continuous two-point limit on $t>0$, locally uniformly. Indeed extract distribution functions on a countable dense set by monotonicity, use the tail bound to keep unit mass, and truncate the Laplace integrals using a slightly larger exponential moment than the compact interval requires. This criterion already tests for loss of spectral mass to infinite energies. Positivity at one separation alone gives no such tightness.

**Why the short-distance result cannot supply this bound on its own.** As a check on this inference, consider the following two model kernels for a real centred square. They are tests of the spectral argument only. Write $k$ for the area pairing of I, line 913, and set

$$
f_q(t)=\frac{d\kappa_\pi^2}{2(\nu q)^2} k(t/a_q)^2\;,\qquad
\widetilde f_q(t)=e^{-t/\sqrt{ua_q}} f_q(t)\;.
$$

Both are Laplace transforms of positive measures, since the additional exponential translates the spectral measure. On $t\leq a_q(\log q)^\sigma$ their ratio tends uniformly to one for every fixed $\sigma$. Thus they have the same scaling constants including the second difference of I. For large $s$, $s^4 k(s)\to1/\pi^2$ by the normal-displacement area formula for $D_{12,12}$ in the [local product note](POLYNOMIAL_LOCAL_PRODUCTS.md). Hence $f_q(r)/f_q(r_0)\to(r_0/r)^8$ for fixed positive $r$, whereas $\widetilde f_q(r)/\widetilde f_q(r_0)\to\infty$ for $0<r<r_0$. This example shows exactly which inference from short-distance asymptotics and spectral positivity would fail. It makes no assertion that either model is a Yang–Mills correlation.

## 2. A Test on Sixteen Cells

Let $P_{A,q}(x)$ be any prescribed finite linear combination of placed disjoint lists, including the identity, supported within distance $\rho_q\to0$ of $x$. It can include point splitting, numerical mixing, or finite differences. Let a prime on the level denote an independently chosen resolution. We use I's selected cutoff sequence in [`eq:rotated-limit`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L860), including the orientation factors $c(C)$ in front of `eq:placed-word`. Write $F_K$ for the lattice realisation of any such finite linear combination. Its numerical factors are kept fixed when shortening the ambient torus. Use the same reference prescription for both levels. In particular all finite linear combinations below use a **common** field.

Fix $b=uL^j$ with integer $j$. Translate the centre to the middle of a cube of side $b$, so all supports under consideration lie in its interior with positive margin. One may instead take a compact family of centres with this margin. On the torus of period $2b$ tile by sixteen copies of the cube. Reflect the **actual** test, conjugating at each reflection as in [I, `lem:chessboard`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L273). Define

$$
N_b(F)=\limsup_{K\to\infty}
\left(\mathbb E_{K,2b}\prod_{\sigma\in\{0,1\}^4}\vartheta_\sigma F_K\right)^{1/16}\;.
$$

The upper limit uses the selected sequence. The quantity inside the root is nonnegative. It is defined even when only an upper limit is known for the finite-period mixed levels. We use the value $+\infty$ if necessary. This definition does not require independent choices of an extension on the short torus. All the coefficients of $F_K$ are inherited from its original realisation. One can evaluate the expression by the finite sum

$$
\sum_{(i_\sigma)}\left(\prod_\sigma c_{i_\sigma,K}^{[\sigma]}\right)
\mathbb E_{K,2b}\prod_\sigma\vartheta_\sigma Y_{i_\sigma,K}\;,\qquad
F_K=\sum_i c_{i,K}Y_{i,K}\;,
$$

where $[\sigma]$ conjugates for odd parity. One must retain the signs of the coefficients. Loops from two alternatives in the same cell never appear together.

**Proposition 3 (Interval Estimate).** With $A_b$ of [I, `prop:interval-insertions`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1143) and the test in the time interval $(0,b)$,

$$
\|A_b(F)\|\leq C_b N_b(F)\;,\qquad
C_b=\exp\left(b^4\limsup_{s\to\infty}\limsup_{K\to\infty}
[p_K(2b)-p_K(T_s)]\right)<\infty\;.
$$

**Proof.** Keep the middle interval width and the spatial cube side both equal to $b$ in I, lines 1152–1167. At period $T_s$ the normalised Schatten factor for that interval is the $(T_s/b)$th root of the alternating expectation in time. Reflect in the remaining three directions to bound it by the $(T_s/b)^4$th root of the fully reflected expectation. This uses the support margin and the trace Hölder inequality for the whole test, so it includes differences. For the unnormalised array in each direction, shortening an even count $2l$ to two increases the root since $(\operatorname{Tr}((G^*G)^l))^{1/(2l)}\leq(\operatorname{Tr}(G^*G))^{1/2}$ for the occupied slab kernel $G$. Dividing by the partition functions gives exactly the pressure cost displayed above.

For a short $2b$ the pressure cost is still finite. Telescope from $2b$ to a sufficiently large **fixed** cube $2bL^k$ using [I, `U:prop:pressure`, proof with ratio $L$](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3486), then apply [I, `sec:pressure-losses`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2380). The number of short comparisons depends on $b$ alone. The end intervals carrying a fixed test vector are bounded as in I by shortening to a sufficiently large fixed cube, independently of the number of middle intervals. Thus on the dense list domain, with $D=A_b(F)^*A_b(F)$,

$$
0\leq\langle V,D^lV\rangle\leq C_V^2(C_bN_b(F))^{2l}\;.
$$

First take the cutoff and volume limits for fixed $l$. Then apply I, `eq:interval-powers`, for powers of two and let $l$ increase. This proves the bound. $\square$

## 3. A Sufficient Condition for Separated Correlations

For each of the labels under consideration and each sufficiently small fixed $b=uL^j$, require

$$
\lim_{Q\to\infty}\ \sup_{q,q'\geq Q}\ \sup_{g}
N_b\left(gP_{A,q'}-gP_{A,q}\right)=0\;. \tag{1}
$$

Here $g$ places the centred probe at the middle of the cell with any required common orthogonal orientation. The notation includes transformation of coefficients if components are combined. It suffices to use bounds for a basis of component probes with all needed orientations. Require also bounded interval norms over the orientations at one sufficiently fine starting level for each $b$. For a fixed finite pattern this follows from the proof of I, `prop:interval-insertions`, shortening to a large enough cube and using the compact placement bounds there. Alternatively one may state (1) on a finite set of orientations for pointwise results using just those directions.

**Theorem 4 (Conditional Interacting Limit).** Under (1), mixed correlations of finitely many such probes at distinct points converge locally uniformly as their levels tend independently to infinity. Fixed spectator lists may be included whenever a common slicing separates the shrinking probes from the spectator supports by positive time gaps. The limits are continuous off the point diagonals and respect permutations, conjugation, and reflection positivity for disjoint positive-side lists. A covariant family of probe prescriptions retains its covariance. With the reference normalisation of Section 1 the indicated two-point value remains nonzero.

**Proof.** For a finite set of distinct centres choose a unit vector not perpendicular to any pair difference. This gives a strictly positive minimum time gap, also on a neighbourhood. Rotate this direction to time using I, `thm:euclidean`. A compact family of configurations is covered by finitely many such neighbourhoods. Choose $b$ smaller than the gaps in each chart. Each sufficiently fine probe fits into an interval of width $b$ centred at its time and a spatial cube of the same side. The interval operator has the same norm after spatial translation by unitary covariance. Proposition 3 and (1) therefore give a uniformly Cauchy family in operator norm for each slot, and the initial bound gives a common norm bound. By the multiplication identity of I, the correlation is a vacuum matrix element of these ordered operators separated by empty transfer contractions. Telescoping the product costs at most the sum of the individual norm differences times the remaining norm bounds. This proves the asserted joint limit and its independence of the chosen slicing. It also gives convergence after integration on compact separated test supports. Reflection positivity follows by taking entrywise limits of finite Gram matrices, transforming every reflected stencil with its coefficients. The reference value is exact at each level. $\square$

An alternative sufficient estimate is $\sum_q\sup_g N_b(gP_{A,q+1}-gP_{A,q})<\infty$. Apply Proposition 3 at consecutive levels and sum in operator norm. It is unnecessary to assume a triangle inequality for $N_b$.

For a rotation multiplet assigned only on coordinate axes there is an additional identification problem. For instance if a scalar is defined by a sum of six plane probes, rotate the entire stencil and require the norm of the difference from the original to tend to zero. For a tensor compare with the appropriate linear combination of basis stencils. The theorem applied to the difference gives precisely that identification. Discrete symmetry alone does not impose it.

## 4. The Remaining Estimate in Wilson Variables

For the dimension-four square candidate of the main note write $Z_q$ for a possible extra scalar matching, $m_q$ for its reference expectation of $w_q$, and $b_q=-2\nu q Z_q/(\kappa_\pi a_q^4)$. The explicit consecutive difference in a cell is

$$
F_K=b_{q+1}w_{K,q+1}-b_qw_{K,q}+
(b_qm_q-b_{q+1}m_{q+1})1\;.
$$

Thus the consecutive-level test needs a signed $3^{16}$-term sum before resolving real parts. A bound by $C_b(1+q)^{-16(1+\eta)}$ on the upper limit of this **whole expectation**, with $\eta>0$, would suffice. Without the $16$th root the power cannot be read as a summability exponent. For the reference prescription use $b_q=-r_0^{-4}/\sqrt{C_q(r_0)}$.

The obstruction can be located precisely.

* W, [`thm:cauchy`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4231), uses S, [`prop:dressed-loops-two-runs`](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5743), for a change of **mesh** at fixed contours. The expression above changes the contours and their stopping scales at the same mesh.
* The small-cube argument controls patterns of fixed diameter in square units. In (1) the reflected copies have separation of order $b/a_q$. For $Z_q=1$ the factor per slot grows as $qL^{4q}$ up to fixed units. An absolute error tending to zero in the dimensionless square variables is therefore insufficient.
* A direct RG proof would have to continue the centred mark past its own stop, isolating the identity, the full quadratic colour contractions, and the remainder. One needs an estimate on the **difference after matching** at the common larger scale, including the large-field terms of C and the connected conditional terms in the main note. Subtracting the flat value of a single bracket does not implement this matching.
* Even convergence of the normalised two-point function in one channel would leave the all-order estimate and probe independence to prove. I, [`cor:square-time-zero`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1249), gives a further reason to keep the empty time gaps positive.

For this independently prescribed scalar normalisation the test above is only sufficient. The [quadratic matching proof](POLYNOMIAL_CONTINUUM_LIMIT.md) and the [general proof](POLYNOMIAL_ALL_INSERTIONS.md) allow operator mixing and use their own fixed finite renormalisation conditions. The latter has a [distributional extension](POLYNOMIAL_CONTACT_TERMS.md).
