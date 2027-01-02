# Bounded Functions of Finitely Many Two-Square Measurements

We use [the linear measurement calculation](POLYNOMIAL_TWO_SQUARE_MEASUREMENTS.md), including its ultraviolet Gram comparison. The extra input here is the short-range reverse draw of [F, lines 389–393](YM4_Factoriality/YM4_Factoriality.tex#L389). We must distinguish a bounded function of several **Euclidean random variables** from the spectral function of a local Minkowski operator. For the measurements of F some inputs occur at different Euclidean times. We construct a vacuum column of the former. There is no joint spectral calculus for the real time polynomial approximants.

## 1. Statement

Take any fixed finite list of the centred quadratic measurements $G_{1j},\ldots,G_{nj}$ of [Section 1](POLYNOMIAL_TWO_SQUARE_MEASUREMENTS.md#1-which-vectors-are-being-recovered), all within bounded rescaled distance on a common row. Allow common input readings and overlapping supports between measurements. Use the same resolutions $a=a_j$, $B=a_j/a_l\asymp j^\kappa$, and a common positive translation $b_j=O(\epsilon a)$ large enough for the entire time range. Take $\kappa$ small enough for F's estimates on the common bounded patch. Let $G_i^0$ denote the centred inner product of the corresponding smooth real magnetic currents in the free equal-time Gaussian law. The colour index is summed. Write $\nu$ for the joint law of the $G_i^0$.

For a bounded real Borel function $h$ on $\mathbb R^n$ continuous $\nu$-almost everywhere we obtain
$$
 \begin{split}
 V_j(h)&=[\tau_{b_j} h(G_{1j},\ldots,G_{nj})],\\
 \|V_j(h)\|^2&\longrightarrow \int h^2\,d\nu,\\
 \operatorname{dist}_{\mathbb R}
       (V_j(h),K_N(O_{a_j j^{1+\eta}}))&\longrightarrow0
                                  \qquad(\eta>0).                 \tag{1}
 \end{split}
$$
In particular finite threshold decisions whose boundaries are null for $\nu$ are allowed. The conclusion also applies to bounded continuous functions of the frame Gram entries calculated by inversion away from a null singular set. More generally one may replace the table by any other bounded table differing by $o(1)$ in probability in the selected law. This last assertion is only for a common uniform bound, by probability second-norm convergence and reflection positivity.

The proof approximates $h$ in a fixed finite-dimensional probability law. For each monomial we place the factors at **distinct** positive scaled times and prove a mixed limit against the original bounded table. The number of factors may be arbitrarily large but is fixed before the ultraviolet limit.

## 2. The law of the bounded table

At the comparison cutoff use the same forward history down to $l$ on the whole patch. For any fixed finite set of scaled row times, including times converging to one another, F's estimate of the centred product gives
$$
 \|G_{ij}(s)-Q_{ij}(s,V_l)\|_2=o(1),                              \tag{2}
$$
where $s$ is in units of $a$ and the actual shift is rounded to a grid-$l$ vector. Here $Q_{ij}$ is the centred quadratic of the two smooth linear currents in common tree coordinates. One can centre on the comparison cube by [the shrinking-box estimate](POLYNOMIAL_SELECTED_MEASUREMENTS.md#1-comparison-on-a-shrinking-box) and the moment bound of the linear note. Changing the trees gives the same error as in its Section 2. For the reflected list use the reflected calculation. The time-zero magnetic components and the real parts of the spatial traces have positive reflection sign. Every time position of the observed table, its reflection and the extra shifts can be chosen on this grid at the level of the common displacement. The finer offsets remain those of the original table.

For precision, the finite list of quadratic variables $Q_{ij}$ has convergence of all fixed joint moments and convergence in distribution to the corresponding Gaussian quadratics at those limiting times. Apply [F, the graph lemma](YM4_Factoriality/YM4_Factoriality.tex#L448) on a tree and chords of a fixed enlargement with side $O(B)$ in grid units. In tree coordinates use the scaled logarithms clipped on the regular chart. Their polynomial expressions have polynomial bounds on the whole graph. The negligible excess in the graph comparison pays any fixed polynomial cost. The relative density tolerance on the other part multiplies a bounded Gaussian moment. One may remove the logarithm cut in the Gaussian by its tails, as in F. These statements apply to each fixed moment order with the same small $\kappa$, since increasing the order increases the required power for the negligible excess, while the relative tolerance need only tend to zero.

The reference covariance converges by the smooth-current Fourier calculation of [F, lines 1915–1931](YM4_Factoriality/YM4_Factoriality.tex#L1915). At arbitrary scaled time difference $s$ it uses $e^{-|s||\mathbf p|}$ in place of $e^{-|\mathbf p|}$. Equivalently use the sampled Newton pairing on the translated squares. For time differences approaching zero the contraction estimate of the linear note gives continuity. Normalise the linear currents in the same Hessian units throughout. This proves the joint convergence just stated.

By (2), the bounded table and its reflection converge in law to $h(G^0)$ evaluated twice on the **same** equal-time vector. Indeed both lists have limiting centre time zero and use the common reached field. Transfer their bounded product to the selected state by (1) of the shrinking-box note. This proves the norm assertion in (1). If the final discontinuities occur on sets with mass in a particular prelimit law, one can use the probability representatives of the real readings on that law. Alternatively choose continuity thresholds for all the countably many prelimit laws, with a vanishing displacement away from the specified threshold. The difference has vanishing probability by the limiting null-boundary condition.

## 3. Extra columns with separated times

For a real monomial $p(x)=x_{i_1}\cdots x_{i_m}$ take separate times $s_k=k t$ with $t>0$ fixed. Write
$$
 L_j(p,t)=\left[\prod_{k=1}^m G_{i_k j}(s_k)\right].
$$
Use $L_j(1,t)=\Omega$ and extend by real linearity with a fixed ordering. These are reflection columns of Euclidean products. Equivalently they are products of the real readings separated by positive heats. At fixed $t$ and sufficiently large $j$ all the reading times from different factors have a strict gap. A product may be defined by taking bounded clips, using the one-sided multiplier bounds of F at the intervening gaps. Below, clipping can also be removed in scalar pairings by cutting successively between the factors.

The Gram comparison of Section 3 of the linear note applies with any fixed multiplicity at these times. To verify this, in each term of a Gram product select **one** polygon per factor. On either side the actual time gaps are at least $t a/2$ for large $j$. Across the reflection the gap is positive as well. Include the polynomial probe on the opposite side when used. In the array calculation a fixed multiplicity multiplies the bound on slot count and the number of distinguished supports by a fixed constant. The untouched-slot bound and the $e^{-c_tR}$ cross-entry bound still apply. In the last integral one uses the fixed-degree estimate of [the joint moment proof, Section 5](OPE_UV_MOMENTS.md#5-the-last-integral-for-any-fixed-moment). The order of the moment enters the required cell size exponent, which can be chosen after the monomial. The same estimates hold for any suffix of a monomial translated so it begins at least $t/4$ above a new reflection plane.

In the limiting Wick calculation the mixed path difference can be applied to each factor before taking its pairings. Covariances are multilinear in the currents and there are no contractions within a Wick square. Thus the vector is the free ordered product of the smoothed centred quadratics at the indicated times. In particular all suffix columns have bounded norm at fixed $t$. The real approximation argument of [Section 4 of the linear note](POLYNOMIAL_TWO_SQUARE_MEASUREMENTS.md#4-real-local-polynomial-approximants) applies to this product. In its free Wick expansion the internal pairings are real and only the unpaired waves have to be approximated. Their colour indices carry contractions of the original invariant tensors, which are again invariant. The real local approximation therefore holds for $L_j(p,t)$ for every fixed real polynomial and $t$. Its limiting squared norm tends to $\int p^2\,d\nu$ as $t\downarrow0$, by continuity of the smooth-current covariances. No coincident unsmeared paths are used in this reasoning.

## 4. Pairing a bounded table with the separated product

The mixed assertion needed for (1) is
$$
 \lim_{j\to\infty}\langle V_j(h),L_j(p,t)\rangle
  =\mathbb E_{\rm free}\left[h(G^0(0))
                  \prod_{k=1}^m G^0_{i_k}(kt)\right].               \tag{3}
$$
A convergence-in-law argument applied directly to the product would require a uniform integrability estimate. F gives second-norm convergence of each measurement to a quadratic, which by itself is insufficient. We instead use ordered clipping followed by short-range conditional sampling.

### Clipping from the near end

Abbreviate $G_k=G_{i_k j}(s_k)$ and clip it symmetrically at $j^{P_k}$, with $P_k$ to be chosen in increasing order. Write $G_k^c$ for the clipped variable. At both probabilities the fourth moments grow at most as $Cj^C$ by Section 2 of the linear note. Hence
$$
                \|G_k-G_k^c\|_2\le C j^{C-P_k}.
$$
In the selected mixed pairing, replace the factors in order $1$ through $m$. Cut in the gap just beyond factor $k$. The later product has bounded reflected norm by Section 3. The reflected table, the earlier clips and the present error are on the other side. Their column norm is at most their probability second norm, bounded by
$$
                   C_t\|h\|_\infty j^{C-P_k+\sum_{b<k}P_b}.
$$
For the last factor the later column is the vacuum. These are Hilbert-space cuts at fixed $j$ before taking $j$ large. For unbounded slots on the later side one can first clip at a common height tending to infinity at fixed $j$. Strong convergence of the heated clipped multipliers and their adjoints follows by the heat bound of F on a slightly smaller positive gap, first on bounded row vectors and then by density. At the current slot use its second-norm convergence. This proves the ordered replacement estimate. We can choose the successive exponents to make the sum $o(1)$.

The resulting bounded integrand grows at most polynomially in $j$. All its raw supports lie in a box of radius $C_{m,t} a$. By (1) of the shrinking-box note, replace the selected law by the ordinary comparison law with $o(1)$ error. This applies to the joint test itself before passing to the limiting finite-resolution variables. A continuity-set approximation to $h$ can be made after the estimates, as described at the end of Section 2, or one may first work with bounded continuous $h$. For the latter approach, approximate any permitted $h$ in $L^2(\nu)$ by bounded continuous functions. The norm calculation of Section 2 applied to their differences and boundedness of $L_j(p,t)$ justify passage to $h$. We use this latter approach.

### Disjoint reverse draws

Condition now on $V_l$ in the ordinary comparison probability. Each of the $m+1$ observation groups is a function of microscopic links in a box of polynomial size in grid-$l$ units. The table comprises a single group in a thin time interval about zero, even where its individual supports overlap. In time the groups are separated by at least $c_t B$ grid units. In [F's polynomial-box reverse sampling](YM4_Factoriality/YM4_Factoriality.tex#L391) take the range exponent $\epsilon'<\kappa$. The input neighbourhoods of different groups are disjoint eventually. The random variables for the separate reverse draws are independent with $V_l$ held fixed. The total variation error in the joint law with $V_l$ retained is $O_D(j^{-D})$ for every fixed $D$. This step uses the small-range version of the sampling estimate. The full-volume range $l^{60}$ would be too large.

For a bounded product the exact joint expectation can thus be replaced by the integral of the product of the **true** individual conditional means. Indeed compare first to the independent reverse kernels, then compare each marginal back by the same joint variation estimate and disintegration. The cost is at most $(m+2)$ times the variation error times the product of the bounds. This is negligible for our fixed clipping exponents. Put
$$
     H_j=\mathbb E[\Theta(\tau_{b_j} h(G))\mid V_l],
     \qquad U_k^c=\mathbb E[G_k^c\mid V_l],\qquad
     U_k=\mathbb E[G_k\mid V_l].
$$
The last expression to evaluate is $\mathbb E[H_j\prod_k U_k^c]$.

### Removing clips from the far end

On a common regular event $\mathcal R_j$ of complement smaller than any inverse power one has
$$
      |U_k|\le C j^{C_0},\qquad
      \|1_{\mathcal R_j}(U_k-Q_{i_kj}(s_k,V_l))\|_{p}=o(1)
                          \quad\text{for each fixed }p<\infty .     \tag{4}
$$
The second statement uses more than Jensen applied to (2). Here are the details. On the reached regular patch the conditional expression in [F, line 1859](YM4_Factoriality/YM4_Factoriality.tex#L1859) has a pointwise Taylor remainder $O(P_j B^{C_0} j^{-1/2})$ after normalisation, apart from the centring constant. The conditional normalisation and the absence of distant mandatory records use the regular event of [F, line 1831](YM4_Factoriality/YM4_Factoriality.tex#L1831). Use the regular estimates on a common polynomial enlargement for the finitely many slots. The subtraction of a constant is harmless since the original fourth moments are at most polynomial and the omitted probability is negligible. What remains is an actual polynomial of degree at most two in the common scaled tree coordinates, with polynomial coefficient bounds, including the averaged deterministic linear currents. Changing from local trees to a common tree in the linear terms costs $O(P_jB^C j^{-1/2})$ by the return estimate in F. Make $\kappa$ small once for these errors.

Subtract $Q_{i_kj}$ from this degree-two polynomial. Its second norm tends to zero by (2), conditional Jensen and the regular Taylor estimate. The graph lemma transfers this to the Gaussian second norm. For this transfer first remove the exceptional part using the polynomial bounds on clipped coordinates and negligible probability. The relative tolerance gives both inequalities between the remaining positive integrals up to a factor tending to one. Gaussian tails remove the coordinate clips. A degree-two Gaussian polynomial has $p$th norm bounded by $C_p$ times its second norm independently of the number of coordinates. This follows by diagonalising its quadratic part and applying Wick's rule for each even moment, bounding every cycle by powers of the squared coefficient sum. Transfer back by the same graph comparison. This proves (4). The regular event used for the conditional expression may involve further histories. When a bad set is estimated in the joint integral, drop the reached configurations on which its conditional probability exceeds the square root of the original bound. Polynomially bounded errors then remain negligible. More explicitly, for a discarded history event $D_j$ of negligible probability, $\|\mathbb E[1_{D_j}|G_k|\mid V_l]\|_2\le\mathbb P(D_j)^{1/4}\|G_k\|_4$ by Jensen and Cauchy–Schwarz. Drop the reached configurations on which this conditional error exceeds $j^{-1}$. Their probability is smaller than every inverse power, and the residual error is uniformly bounded by $j^{-1}$. This avoids any assumption about typical conditional moments on individual reached configurations.

Restrict the clipped product first to $\mathcal R_j$, at negligible cost. Replace $U_k^c$ by $U_k$ **in reverse order**. At step $k$ the loss in the integral is at most
$$
 C\|h\|_\infty j^{C-P_k+(m-k)C_0+\sum_{b<k}P_b},
$$
using the first norm of the clipped tail and the pointwise bound for the already restored later factors. Choose $P_k>C+mC_0+2+\sum_{b<k}P_b$ at the outset. This meets both requirements. There is no need for uniform bounds on high moments of the unconditioned $G_k$.

By (4) and Hölder we can now use the product of the reached quadratics. Since $h$ is bounded and continuous, (2) on the reflected side gives convergence in second norm of $H_j$ to the same function of the corresponding reached quadratics. Their joint Gaussian comparison, uniform moment bounds and the common time limit on the reflected side prove (3).

## 5. Finite nonlinear operations

Polynomials are dense in $L^2(\nu)$. Each coordinate is a quadratic in a fixed finite list of jointly normal variables, so $\int e^{c|x|}\,d\nu<\infty$ for small $c>0$. If $f\in L^2(\nu)$ is orthogonal to all polynomials, the Fourier transform of $f\,d\nu$ is analytic on a strip and all its derivatives vanish at the origin. Uniqueness gives $f=0$. Take a real polynomial $p$ approximating $h$. By Sections 2–4,
$$
       \lim_{t\downarrow0}\lim_{j\to\infty}
              \|V_j(h)-L_j(p,t)\|^2=\int |h-p|^2\,d\nu .
$$
First fix $p$, then take $t$ small and fixed and apply the local real approximation of Section 3. Finally send the polynomial approximation error to zero. This proves (1).

For example take the finitely many inner products specifying the three frame blocks in [F, lines 1899–1915](YM4_Factoriality/YM4_Factoriality.tex#L1899), restoring the deterministic means. The singular set of the Gram inverses is null by F's nonsingularity estimate. Any fixed bounded continuous function of the recovered Gram matrix and its positive square root satisfies (1). The same holds for an indicator separated by a threshold with no limiting atom. A choice of shrinking singular-value cutoff changes a bounded output by $o(1)$ in probability if it agrees away from that cutoff. The proof also covers a fixed rounding whose bins have limiting null boundaries. It gives no uniform approximation for an increasing number of bins or an increasing number of sites.

The result does not by itself control the unaveraged observations, all the higher invariant scores of F, or the growing joint table supplied to the probability kernel. Nor does it identify the column of a bounded Euclidean table with a bounded operator of the polynomial algebra. In particular (1) gives asymptotic norm approximation. Membership at fixed resolution remains open.

## 6. Actual time-zero projections for fixed decisions

There is a further localisation consequence. Let $h=1_D$ with $\nu(\partial D)=0$, and write $p=\nu(D)$. There are **projections in the original Wilson net** such that, for any fixed $\eta>0$,
$$
 \begin{split}
    E_j&\in M(O_{a_j j^{1+\eta}}),\qquad
       \|E_j\Omega-V_j(h)\|\to0,\\
    \|E_j\Omega\|^2&\to p,\qquad
    \operatorname{dist}_{\mathbb R}
        (E_j\Omega,K_N(O_{a_j j^{1+\eta}}))\to0 .                    \tag{5}
 \end{split}
$$
When $0<p<1$ their centred columns have limiting squared norm $p(1-p)>0$. The proof first localises a prediction on the raw row. It uses no assertion that a time-displaced Euclidean table itself acts by multiplication on that row.

Let $A_j$ be the translated indicator defining $V_j(h)$ before reflection. Fix $j$ and take limits in F's order. It is an observation in a box of radius $r=C a_j$ and has positive clearance at this fixed $j$. For continuity thresholds take the actual microscopic indicator $A_{j,K}$. For a general decision use bounded continuous approximations and then continuity thresholds with $o(1)$ error in probability as $j$ grows. The variables before reflection can always be chosen to be indicators in this step. For example approximate $D$ in $\nu$-measure by finite unions of boxes with null boundaries, then choose endpoints avoiding also the countably many limiting prelimit marginal atoms. Take a sufficiently slow diagonal in the finite menu. Reflection contraction preserves the $o(1)$ error of columns.

By [F's row lemma](YM4_Factoriality/YM4_Factoriality.tex#L1427),
$$
 V_j(h)=P_{\mathsf X_0} A_j,\qquad
 \|A_j-P_{\mathsf X_0} A_j\|_2^2
      =\mathbb E A_j-\|V_j(h)\|^2\longrightarrow p-p=0 ,           \tag{6}
$$
up to the permitted approximation. In particular the prediction is itself asymptotically an indicator.

**Shortening the conditioning region.** Let $n_0=1+|\log r|\asymp j$ and $b=n_0^\delta$ for sufficiently small fixed $0<\delta<1$. Retain the part $T$ of the raw spatial row in a concentric box of radius $C'br$, and let $E$ be the remaining row. The following estimate is for the raw row before restriction to the continuous sigma field,
$$
 \limsup_{\rm ord}
      \|P_{T,E} A_{j,K}-P_T A_{j,K}\|_2^2
               \le C b^{-2\kappa_0}+O_D(n_0^{-D}),
       \qquad 3/2<\kappa_0<2.                                    \tag{7}
$$
Here $\kappa_0$ is the exponent of F's face estimate, independent of the smaller scale exponent in $B=j^\kappa$. To check it use the [one-interval bound](YM4_Factoriality/YM4_Factoriality.tex#L742) for the layer of height zero, i.e. all spatial bonds on the plane in the annulus. The single-plane case is also explicit at [F, line 822](YM4_Factoriality/YM4_Factoriality.tex#L822). Place the cuts with fixed slack so the support of $A_{j,K}$ lies strictly inside the inner cut. Leave a little of the retained row outside the outer cut. Use [F's chain lemma](YM4_Factoriality/YM4_Factoriality.tex#L580) with one selected interval and one allowed failure, together with the [change of exterior law](YM4_Factoriality/YM4_Factoriality.tex#L825). The good ratio tolerance is $b^{-\kappa_0}$, and the bad mass can be smaller than any required inverse power. The microscopic depth requirement holds with $j$ fixed. Treat the retained row at the two ends as part of the end records and then condition on it by [F, the end comparison](YM4_Factoriality/YM4_Factoriality.tex#L433). This gives excess at tolerance $C b^{-\kappa_0}$ and cost $O_D(n_0^{-D})$ between the inner test and $E$ given $T$.

For completeness, against a unit bounded inner test the part of the joint density within the tolerance contributes at most $C b^{-\kappa_0}$ to the conditional mean difference. The rest has integrated absolute mass $O_D(n_0^{-D})$. Since the original mean difference is bounded by two, its square has the bound in (7). The supremum over the inner test can be taken after this estimate.

**Passing to an operator.** The bounded predictor $P_T A_{j,K}$ is a function only of the specified microscopic spatial links, even though its numerical kernel may depend on the preparation. Let $g_j$ be the conditional expectation of its probability representative on $\mathcal F_0^c$. The orthogonal projection onto this space fixes the full-row prediction in (6), so $\|g_j-V_j(h)\|_2\to0$ by (7). Section 1 of [the local generation argument](POLYNOMIAL_FACTORIALITY_LOCAL.md#1-compression-of-a-bounded-observation-on-the-raw-row) places $M_{g_j}$ in $M(O_{a_j j^{1+\eta}})$. Indeed the row box fits inside its base with room for large $j$. For this use the resolution of the singleton-time kernel goes to infinity at **each fixed** $j$. The proof uses only the bounded table crossing and does not use the later regularisation of macroscopic paths. Also $0\le g_j\le1$.

Put $E_j=1_{[1/2,1]}(M_{g_j})$. Since $A_j$ is an indicator,
$$
      \|E_j\Omega-A_j\|_2\le 2\|g_j-A_j\|_2=o(1)
$$
in the probability space. This proves (5) by (6) and (1). A fixed finite partition may be treated simultaneously by predicting all its indicators and choosing the largest predicted entry with a fixed tie rule. If that choice is wrong at least one entry has error at least $1/2$. Summing the squared errors of this fixed list gives the same conclusion with mutually orthogonal projections of sum one.

**Limit of the conclusion.** For a *fixed* bounded local self-adjoint operator, zero distance of its vector to the corresponding real space gives membership by the resolvent proof in [the local note](POLYNOMIAL_FACTORIALITY_LOCAL.md#5-a-local-test-involving-only-real-vacuum-vectors). In (5) the operator, algebra and tolerance vary. In particular applying the spectral cut to $M_{g_j}$ is justified by multiplication on the raw probability representation after conditioning. The same reasoning does not permit cutting a polynomial approximant known only on $\Omega$. To prove equality by the fixed-resolution criterion one still needs to control the reconstruction of a fixed observable as the array size increases.
