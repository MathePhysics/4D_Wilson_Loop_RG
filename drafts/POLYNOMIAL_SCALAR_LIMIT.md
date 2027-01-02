# A Common Retained-Field Law for All Local Polynomials

We use [the four manuscript inputs](RENORMALISED_POLYNOMIALS.md). Our use of the scalar construction of I is on the **straight** lattice. We need to compare different cutoffs. [I, `M:prop:scp-tv`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2361) compares two orientations at a common cutoff, where equality of the scalar coefficients is known beforehand. Here we prove the corresponding convergence of the strength as well. The argument uses the vacuum energy subtraction in the original density construction.

## S1 Pressure Accuracy from the Native Construction

Let $h_j=uL^{-j}$, $P=2L^b h_j$ with $b$ a sufficiently large fixed positive integer, $Z_K$ the original Wilson integral with Haar probability on each bond, and

$$
d_{K,j}=\log Z_K(P)-L^{-4}\log Z_K(LP)\;.
$$

We write $\operatorname{osc}_K$ for the limit as $a\to\infty$ of the supremum of pair differences in modulus over $K,K'\geq a$. With constants allowed to depend on $b$, for large $j$,

$$
\operatorname{osc}_K d_{K,j}=O(j^{-2})\;. \tag{S1}
$$

**Proof.** Use [I, `U:lem:period`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3426) at level $q=j$, with the **original** bare trajectory on the two short periods. The stop in W is $K-j_q$. Keep $j$ fixed while taking the oscillation. In the notation of [I, lines 3486–3502](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3486) the terminal counts are $N=2L^{b+j_q-j}$ and $LN$, $x=g_{K-j_q}^{-2}\asymp j$, and $N\asymp(\log j)^2$ for large $j$. The label with no failures has a constant $-E_N$ and a remaining exponent which is zero at identity. The estimate of I, line 3491, gives

$$
|E_N-L^{-4}E_{LN}|\leq C N^4(e^{-cN}+x^{4-\kappa_0/2})=O(j^{-2})\;,
$$

since $\kappa_0\geq13$. The estimate includes the uncollected terms. A separate extensive constant for each period would not suffice.

On either terminal grid restrict to the same set at every sufficiently late cutoff, namely maximum terminal plaquette defect at most $j^{-1/2}(\log j)^6$. The trivial tests are one there. In fact in [I, line 3502](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3502) the argument for $Ct(\log x)^5$ needs only the small-field neighbourhood and $2B_3$ times the defect to be $o(\varepsilon_\ell)$, which still hold. Outside the set the action on the trivial label satisfies $xH_N\geq c(\log j)^{12}$ by [S, `eq:action-lower-bound`](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L91). The relative mass discarded, including nontrivial labels, is bounded by

$$
\exp\big(C(\log j)^9-c(\log j)^{12}\big)+
\exp\big(C(\log j)^9-c(\log j)^{2p_1-28}\big)=O(j^{-a})
$$

for each fixed $a$, by the same line of I and $2p_1-28>9$.

We explain the two-cutoff input on this common set. The exponents with the trivial constants removed differ at consecutive cutoffs by at most

$$
C N^4\big(e^{-cH}+H^{2-a_*}+(1+H)w\big)\;,
$$

by [S, `prop:two-run-stopping`](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5537), with $P$ in that proposition equal to **zero** (no component volume). This is the summable part of [W, `eq:cauchy-sequence`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4260). For clarity about restriction to the shorter period, the input used here is the trivial-label case of the proof in S, lines 5545–5567. Both sequences are full at every index. The shared grids have the same spacings, parameters and lifting margins by [I, lines 3431–3462](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3431), applied to both prefixes. The tuned couplings and their difference estimates are those on the original trajectory, with no new terminal equation at $K-j_q$. The regular-family comparisons use the same local domains on the lifts. The period bound there uses the number of sites at a shared scale and the admissible grids, with $m_T+q=b$ or $b+1$. In S the number of determining sites is $N^4$ or $(LN)^4$, all on the last layer. The earlier-family tail and the local pullback at the last orders use the ratios of spacings and the full regions. There are no component, boundary, missing-site, or shell terms to estimate. The large-domain estimates retain the domain exponential on the actual quotient. Thus the restriction uses neither a volume lower bound in units of $u$ nor the existence of steps on that period below the stop. Equivalently one can measure the entire comparison prefix in units of $h_{j_q}$, as in I, line 3432. The only backward estimate extending beyond the prefix is the coupling comparison [W, lines 4239–4248](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4239) already on the original trajectories.

For fixed $j$ the integrals of the two exponentials over the common set are against the same product Haar probability. The log of each integral is Cauchy by the supremum bound. Restoring first the discarded mass and then the two constants proves (S1). $\square$

We will also use the individual size estimate (M3) and the strength comparison (M1) in [the matching note](POLYNOMIAL_MATCHING.md). They apply whenever the straight construction has reached this grid with the bounded lower lists and the plaquette comparisons of I. Their proofs concern the original $Z_K$ alone.

## S2 One Choice of Grids and Local Kernels

Choose $M=L^n$ sufficiently large for the unmarked estimates of I. Use terminal indices divisible by $n$. At cutoff $K$ take the first combined block to be the sharp straight step of ratio $L$ followed by $n+d-1$ ordinary elementary projections, where $1\leq d\leq n$ and $K-d$ is divisible by $n$. Subsequently integrate at ratio $M$. Thus the exceptional ratio is in $[LM,M^2]$. Here are the choices needed to allow these finitely many exceptional blocks.

* The projections, stationarity, and path disjointness for the first step are those of [I, lines 1697–1724](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1697). The regular bounds in [I, `prop:regular-lift`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1791) are uniform in the number of further elementary projections. In the real comparison the first projection has fixed loss and all subsequent elementary steps have the same contraction of defects [I, lines 1936–1953](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1936).
* In the single-block estimates of I, Parts M and U, apply the exceptional estimate with the ordinary part $M'=L^{n+d-1}$, between $M$ and $M^2$. The trial constants, forest multiplicities, and reciprocals of lower rates with polynomial dependence on $M'$ are still bounded by fixed powers of $M$. Choose the bottom support exponent below their common trial rates, then the threshold, the taper parameters and the small bottom radii using these powers. In the taper use width at least $(M')^2$ on that block. The radius charges in I, lines 3106–3114, have the same smallness since $(1+\log M')^8/M'=o(1)$ uniformly and any power of $M$ times $\exp(-c(1+\log M)^2)$ tends to zero. The first lower list is empty. The determinant and first ordinary source on these blocks need only a common finite bound after $M$ is fixed.
* Use I's switch to the **same** limiting regular lift and reference, with one fixed choice of the regular continuation and masks for all cutoffs. Its justification [I, lines 2527–2562](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2527) compares successive microscopic depths. The exact regular stationary value before the switch is independent of grouping, by nesting. The switch estimate at [I, lines 3171–3201](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3171) is unchanged by moving the chosen depth to the next available block. Use the signed permutation symmetry of the straight history. No class of marks enters these choices.

We need strictly local dependence of tests of a retained field on the original variables. The input to one noisy transition consists of the field $U$ and the local seeds of the deterministic rule in I. Write $W$ for its deterministic output, $Y_s(W)$ for the mean in [I, line 1972](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1972), and $x$ for its incoming strength. On an output link $e$ take a small left logarithm $D_e=\log(Y_{s,e}W_e^{-1})$ in the skew convention. This is well defined since the drift time is small and the real velocity is bounded in I. At output index $j$ set

$$
R_j=\left\lceil C_M(1+\log(2+j))^2\right\rceil\;.
$$

For the reading at $e$ fold the input $W$ in a box of radius $R_j$ about $e$ by the coordinate reflection convention of [I, lines 3140–3144](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3140). More explicitly in each coordinate use the interval spanned by the ends enlarged in both directions by $R_j$, repeat it by even reflection, pull back the vertex frames and invert links whose orientation is reversed. Use the resulting periodic field in the cover formula for $D_e$. Denote the result by $\widetilde D_e$ and put $\widetilde Y_{s,e}=\exp(\widetilde D_e)W_e$. This gives the same value on reversing the link after inversion of the result. It is gauge covariant since the fold pulls back site gauges. Use this mean in the *normalised* chord density

$$
k_x(W,V)=Z_{\rm ch}(x)^{-\#\text{links}}
\exp\left(-\frac{x}{2s}\sum_e|\widetilde Y_{s,e}-V_e|^2\right)\;.
$$

Here the normaliser for one link is the Haar integral of the chord exponential at mean one. It is independent of the mean by Haar translation. Local seeds for rough decisions are independent on their prescribed blocks, with the shared choices used by the links in that block as in I. These transitions leave the unnormalised integrated mass equal to the original $Z_K$.

We check the estimates with this change. The log and its first fixed number of active derivatives have absolutely summable connected records at a positive exponent by the flow estimates of I, lines 1966–1972, and [lines 2517–2525](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2517). Factoring the endpoint and taking a logarithm uses the small drift expansion at the identity with a fixed reserve. In a difference with the folded series retain only supports reaching out of the box, since each shorter reading agrees exactly. Join the folded image to the original support at $e$, keep both including decisions, and reduce the exponent by a fixed factor. The difference has norm $C_M e^{-c_M R_j}$, including derivatives on the smaller chart. Repeated links under the fold are evaluated at the same arguments. A plaquette decision pulls back to an original plaquette decision up to orientation and frame. Hence freezing the same fixed neighbourhoods suffices. The support cost does not include an entire cube of volume $R_j^4$ for a tail of length $R_j$.

Keep the unmodified classical reference, saddle, and precision of I in the calculation. Insert the difference of the two chord **exponents** in the logarithm as an extra ordinary local interaction in the variables $U,V$. Its cost at the enlarged lower rates is $C_M x e^{-c_M R_j}$. For the substitution in $U$ one may first compose with the deterministic projections in that one block. The extra local multiplicity is polynomial in the fixed $M$ and already allowed for the chord in I, `prf:17304`. In the contact expansion the zero-displacement part is a deterministic ordinary source of that size. For the remaining parts use the same expansion $c(0)+c(v)-c(0)+\chi(a_{\mathcal P}-c(v))$ of I, lines 2984–2996. External $V$ is a parameter, so its links and tests add to the determining supports and no integration sites are added by them. The old-link Taylor and contact costs are exactly the lower-list costs in I, lines 2998–3011 and 3039–3046. In particular the real gap is used on the **original** exponent before this ordinary perturbation. No estimate on a derivative of a rough choice is invoked.

At reached large indices we use $x\leq C (1+j)(\log(2+j))^C$ by (M1). To avoid circularity use this as a bootstrap on the *input*. It holds at the bare scale by the tube. On one further step the new term is smaller than any fixed inverse power of $j$, the same lower balls are retained with slack, and the strength increment is bounded. The proof of (M1) at the candidate output uses exactly those bounds and the unchanged mass. The constants there can be fixed first for the enlarged balls in I, independently of the bootstrap constant. The lower bound of (M1) at the candidate output excludes an exit at large $j$, as in I, line 2262. Increasing the minimum $j$ gives the construction down to all sufficiently fine fixed stops.

Consequently for a marked set of retained sites at level $j$ the sites, original bonds, and independent seeds required to sample their field lie in a physical enlargement of radius

$$
r(j)=C_M h_j(1+\log(2+j))^2\;. \tag{S2}
$$

Indeed one step adds at most $C_M(R_j+1)$ output cells. Sum at the geometrically decreasing physical spacings of the preceding steps, using $(1+\log(2+j+in))^2\leq C_M(1+\log(2+j))^2(1+i)^2$. On disjoint such regions the conditional expectations given the original field multiply. This statement concerns support in the original variables and seeds. The kernels can depend on the deterministic scalar coordinates of the history, which depend on no sampled field.

## S3 Comparing Two Strengths

We describe the parameter comparison in detail. It concerns the common part of the histories, after the switch. At fixed grid all sufficiently late cutoffs are in that part. Denote by $a_j=(P,q)$ I's cover list in the weighted ladder and mandatory norms, and by $v_j^\Gamma$ both finite corrections at period $\Gamma$. In **differences** use the smaller common stored log price $\sqrt{1+j}$ per failure for the labelled entries. Each actual history retains its full price $\lambda X_j$. This distinction is only needed to permit comparison of dissimilar strengths.

Let $x=X_{j+n}$ and $X_j=x+t_j$. For some $\eta>0$ and $\rho<1$ the following inequalities hold for two sufficiently late histories. A preceding $\Delta$ denotes a difference, and $d_j=\|\Delta a_j\|$. Denote the shortest output period in mesh units by $l$. Constants are uniform in $j$ above the fixed lower index.

$$
\begin{aligned}
|\Delta t_j|&\leq C j^{-\eta} d_{j+n}+C j^{-1-\eta}|\Delta x|,\\
d_j&\leq \rho d_{j+n}+C j^{-1-\eta}|\Delta x|,\\
\|\Delta v_j^\Gamma\|&\leq C\|\Delta v_{j+n}^\Gamma\|
 +C e^{-cl}(d_{j+n}+j^{-1-\eta}|\Delta x|)\;.
\end{aligned}\tag{S3}
$$

**Proof of the parameter bounds.** In implementing the common steps take the real cutoff on physical displacements $v$ to be $j^{-3/8}$, and the collar parameter of I, line 2939, to be $\lceil A_*\log(2+j)\rceil$. Keep all decompositions, truncations, forests, and chart bases fixed at a given grid, independent of $x$ and the lower lists. Their one-step estimates still apply with a slightly smaller power. Indeed throughout the interval of strengths (M1), $x j^{-9/8}\leq C j^{-1/8}(\log j)^C$, $x j^{-3/4}\geq c j^{1/4}(\log j)^{-C}$, and $x e^{-c\lfloor A_*\log(2+j)/200\rfloor}$ is as small as required by increasing $A_*$. These are respectively the cubic cost, the displacement price and the long classical cost. Every fixed logarithmic loss fits a reduction of the power, for instance to $1/32$. The contact count of I, line 3044, remains negligible compared with the displacement price. The charts, spectral matrices and their approximations do not use the strength, since the straight classical reference is common and its weight is one.

Here is a useful way to perform the strength differentiation. Keep the **physical real displacements** as integration variables, including in the occupation indicators, shortest-log domains, clips, and the taper. Only the Gaussian precision is multiplied by the strength. On a set of $a$ real displacement coordinates with marginal precision $D$ the normalised density used at strength $\zeta$ is

$$
(\zeta/(2\pi))^{a/2}(\det D)^{1/2}\exp(-\zeta v^tDv/2)\;.
$$

Use the positive branch at real $x$ and continue on $|\zeta-x|\leq c_0 x$ with fixed sufficiently small $c_0$. The Gaussian formulas in I, lines 3021–3037, are identities on that disc by Gaussian integration or continuation from positive real values. The ratios of marginal determinants in the joining walks have no strength dependence. The quadratic walk bounds use $|\zeta|\,|v|^2$ in place of $|z|^2$, where $z=\sqrt x\,v$ is used for estimates only. In the bound for a group use the *same* complex multiplier on its real marginal quadratic and on its grouped classical exponent. Their real sum gains the factor $\operatorname{Re}\zeta/x$ in the real gap. All errors for continuation in the external arguments and for approximating the marginal matrices cost at most $1+c_0$ times the old errors. Choose the rate and chart reserves strictly inside that gap. The prefactor change costs at most $(1+c_0)^{a/2}$ per marginal, paid per retained coordinate as in I, line 3037. Coordinates integrated out of a normalised marginal cost nothing. The explicit full Gaussian normalisation and chord normalisation are extensive constants removed before comparison. The full field-dependent log determinant is independent of $x$. Thus no volume factor enters this bound.

More explicitly this continuation leaves the free scalar terms of [I, lines 2998–3017](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2998) bounded by $C j^{-1/32}$ in incidence, and each contracted star of contacts has the estimate of [lines 3039–3046](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3039) with a reduced positive constant in the exponent. The old mandatory estimates in that argument sum the **incoming** occurrences at their actual determining support using the incidence bound, with each old failure witnessed at a contact by I, line 2965. No incoming label is copied into the output. The argument uses an upper bound on the unweighted incoming sum, since weighting the old labels by at least one only increases this sum. In particular one can use a ball in the smaller common input price along the segment of the two lists. The full outgoing reserve is supplied afresh by the real gap. The compensated switch is outside the common interval. The two incidence costs for ordinary compensation in I, lines 3189–3201, are bounded on the same enlarged balls. On complex lists use the same absolute exponential estimate. They fit in the price between the raw output and the smaller stored comparison price. The extra chord term of S2 is linear in $\zeta$ before expansion and negligible throughout the disc.

The tree sums and integrated logarithm are consequently absolutely convergent on this strength disc and on a fixed enlarged coefficient ball, with the same individual chart suprema as in (A2). All input parameter dependence in this construction is holomorphic by using the fixed real variables just described, polynomial insertions, and the uniformly convergent series. In particular one does not differentiate an $x$-dependent indicator or substitute a complex value into an incoming real auxiliary variable. Applying Cauchy's formula on these balls gives the small ordinary error of size $C j^{-1/32}$, its list derivative of the same order, and its strength derivative bounded by $C j^{-1-\eta}$, say with $\eta=1/64$. The nonempty labelled output has the stronger exponential estimate at comparison price, also on both circles.

In the extraction of the strength the shifted ordinary levels have zero constant and quadratic readings. The determinant term is identical. The remaining reading is bounded linearly on the small source, as in I, lines 3155–3169. On the segment use the linear reading of the prepared polynomial at identity, whether or not the intermediate lists are physical. Only the endpoints need the physical identification. Thus the estimate on $\Delta t_j$ follows. In the new lower action subtract the vacuum and the common classical energy with its new coefficient. The difference of the changes of reference is $\Delta t_j$ times that energy, with a fixed norm. The deterministic shift on the difference of the original zero-reading levels costs at most $1/4$ by I, line 3146. The remaining changes of ordinary assignments on nonempty failure sets are multiplied by exponentially small coefficients. This proves the first two inequalities in (S3), with $\rho$ for instance $1/2$ at sufficiently large $j$.

For the last inequality compare the pre-adjustment map on the quotient with its cover projection, as in [I, lines 3148–3153](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3148). At zero incoming finite correction only determining records of length $\geq c l$ can disagree. Keep half the spare exponent before the parameter circles. The same lifting test works throughout both circles because it concerns the indices and decisions. For the strength derivative only the small error depends on $x$ after the explicit extensive constants have been removed. The resulting derivative bounds are $Ce^{-cl}$ in the lists and $Ce^{-cl}j^{-1-\eta}$ in strength, decreasing $c,\eta$ if needed. At nonzero finite correction integrate its first derivative as well. The norm of that correction at input is $O(e^{-cMl})$ by I, `M:eq:scp-finite`. The mixed derivatives on the interior have the same fixed bound, with the extra $j^{-1-\eta}$ when differentiating the small strength-dependent part. A difference in the finite corrections themselves incurs just the fixed crude bound. Project the ordinary reference and assignment changes exactly. The common compensation on a labelled discrepancy and its derivative use the same incident bounds with the spare outgoing price. This proves (S3). $\square$

## S4 The Pressure Detects a Change of Strength

At fixed sufficiently large side in terminal units let $V$ be the site count. Remove the extensive constant of I, `M:eq:scp-density`. With all lower lists on the quotient held fixed, denote the resulting mass with classical coefficient $x$ by $Z^\circ(x)$. On the common history the classical energy $H$ on this grid is independent of $x$. Uniformly for the actual lower lists in their balls, as $x\to\infty$ through the comparison intervals,

$$
\partial_x\log Z^\circ(x)=-\frac{3dV-d}{2x}+o_V(1/x)\;. \tag{S4}
$$

The assertion is for fixed $V$ and includes the possibility $d=3$. We supply the derivative argument, since a bound up to a bounded additive error in the log mass cannot give (S4).

On failures the coefficient and its first $x$ derivative are $O_V(e^{-\sqrt j})$ in the integrated expression by the comparison price, bounded energy at fixed $V$, and the actual nonnegative classical cost. They are negligible after any fixed power of $x$. On passing data the exponent from the lower terms is a positive bounded factor bounded away from zero, with bounded derivatives near the flat set. On weak real data use the anchor-independent total at fixed nearby auxiliary arguments. All estimates apply to each of the two endpoint lists. Use the compact slices of [I, lines 2288–2301](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2288). Proper centralisers are negligible there. Inserting $xH$ keeps them negligible since $xH e^{-xH}\leq C e^{-xH/2}$ and the central comparison is at fixed volume. At a central seam use the coordinates $(Y,B)$ of I. The $Y$ dimension is $3d(V-1)$, its Hessian positive, and its gradient at $Y=0$ vanishes for every sufficiently small $B$ by translation invariance on removing the central seam. With $H_0(B)=H(0,B)$, $H_0$ is comparable to $\Omega(B)^2=\sum_{\mu<\nu}|[B_\mu,B_\nu]|^2$. The constant-field integral concentrates at zero. Taylor expansion in $Y=x^{-1/2}y$, domination by a fixed Gaussian, and concentration in $B$ show that the quadratic $Y$ term contributes $3d(V-1)/2+o(1)$ to the expectation of $xH$. Freezing smooth factors works also with the insertion $xH_0$ since replacing $x$ by $x/2$ has bounded cost by the two-sided shell bounds. These arguments allow a bounded positive weight varying between central seams.

For $d>3$, scale $B=x^{-1/4}b'$. The quartic Taylor polynomial $H_4$ of $H_0$ is comparable to $\Omega^2$ by scaling the inequalities. The function $e^{-c\Omega(b')^2}$ is integrable on $\mathbb R^{4d}$ by the strict shell gain in I, lines 2280–2286. More explicitly on a shell of radius $R\geq1$ the rescaling and the $2d+1/2$ exponent there give $O(R^{-1})$ in the dyadic sum. Dominated convergence, also for the energy insertion, reduces the mean of $xH_0$ to the mean of $H_4$ at weight $e^{-H_4}$. By homogeneity it is $d$.

For $d=3$ use the cross-product description of I. With $r=|B|$, the distance $a$ to the rank-at-most-one cone satisfies $r^2a^2\leq C\Omega^2$, by the singular values of the three by four matrix. Both $H_0$ and $H_4$ vanish with their gradients on that cone. The Taylor remainder has second derivative bounded by $C r^3$ and third derivative by $C r^2$ on the ball of radius $2r$. So does the remainder after applying the Euler derivative $B\cdot\partial_B$, in the second derivative bound. The Euler derivative also vanishes with its gradient on the cone, by differentiating there along the radial line. Taylor expansion from a closest point gives

$$
|B\cdot\partial_B H_0-4H_0|\leq C r^3a^2\leq C'r H_0\;.
$$

Insert a smooth cutoff in the central chart equal to one near zero. The derivative of the cutoff contributes $o(1)$ in the normalised integral by concentration. Integrating the divergence of $B e^{-xH_0}$ and using the same concentration with $xH_0$ gives mean $d+o(1)$ for $xH_0$, even in this logarithmic case. Adding the transverse mean gives $(3dV-d)/2$. This proves (S4).

The derivative of the log mass with respect to a lower list in the comparison norm is bounded by $C_V$. On passing data this follows by a bounded insertion under a positive density. On failures use the smaller comparison price and the finite coefficient extraction at fixed $V$. Along a straight segment of two real lower lists the passing contribution stays positive with the same bounds, and the signed failure mass is negligible. These estimates apply also when the strength is held at the other endpoint of the comparison interval.

## S5 Removing the Cutoff

Let $u_j=\operatorname{osc}_K X_{K,j}$, and let $d_j$ now be the analogous oscillation of the cover lists in their comparison norm. These are finite by (M1) and the uniform balls. Use (S3) at each fixed grid with late cutoffs. Set $\rho<\omega<1$ and

$$
U_j=\sup_{l\geq0}\omega^l u_{j+ln}\;,\qquad
D_j=\sup_{l\geq0}\omega^l d_{j+ln}\;.
$$

The polynomial growth bound ensures finiteness. The second line of (S3) gives $D_j\leq(\rho/\omega)D_j+C_\omega j^{-1-\eta}U_j$. From the first line, comparison of the two neighbouring differences in the **backward** direction gives

$$
U_j\leq u_j+\omega U_j+Cj^{-\eta}D_j+Cj^{-1-\eta}U_j\;.
$$

Absorption at large $j$ yields $U_j\leq C u_j$ and $D_j\leq C j^{-1-\eta}u_j$. At a fixed period with $l$ terminal cells per side the last line of (S3) can be iterated from arbitrarily fine grids. The starting error after $i$ steps is bounded by $C^i e^{-c M^i l}$ and tends to zero. The inhomogeneous series is bounded by

$$
C j^{-1-\eta}u_j \sum_{i\geq0}(C/\omega)^i e^{-c M^i l}\;.
$$

Thus also the finite correction oscillation costs $C_l j^{-1-\eta}u_j$.

Take the periods of (S1). Each straight stop has fixed terminal counts. The extensive constants cancel exactly. By (S4), the derivative of the difference of log masses at fixed lower lists is $(d/2)(1-L^{-4})/x+o(1/x)$ on the entire interval. Its sign is positive for large $j$. The lower-list change costs at most $C_b j^{-1-\eta}u_j$ by the preceding estimates. Using (M1) and taking the oscillation gives

$$
c\, j^{-1}(\log j)^{-C}u_j
\leq O(j^{-2})+ C_b j^{-1-\eta} u_j\;.
$$

Hence $u_j\to0$ as $j\to\infty$. Finally $u_j\leq (1+Cj^{-1-\eta})u_{j+n}$ by (S3) and $d_{j+n}\leq C(j+n)^{-1-\eta}u_{j+n}$. The product of these factors towards finer grids is bounded. Thus $u_j=0$ for every sufficiently large fixed $j$, and the same holds for the two other oscillations.

**Conclusion.** On each fixed sufficiently fine common grid the straight retained law converges in total variation along the full original sequence of cutoffs on each fixed allowed quotient. Indeed the lower lists and scalar coordinate converge and the reduced densities on the fixed grid are Lipschitz on these balls after removal of the extensive constant, by the finite exponential and polynomial formula of I, lines 2370–2372. A passing neighbourhood gives the lower mass. On each fixed finite interval of such grids the conditional kernels also converge uniformly in total variation in their output at fixed input. The deterministic rules and masks are common there and only the scalar strengths in the normalised noise vary. The last densities converge also with any fixed number of output derivatives, since the output enters only the final chord on a compact group. These assertions refer to the auxiliary laws. The physical integral at every cutoff is still the original one.
