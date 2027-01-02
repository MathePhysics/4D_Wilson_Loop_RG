# The marked renormalisation group for the polynomial and Wilson OPE

Sections 1–11 follow the [asymptotic expansion](OPE_YM4.md) from the microscopic probability to continuum measurements. The four main manuscripts are taken as inputs. P gives the continuum correlation for every fixed finite list of separated renormalised polynomials and admissible Wilson loops. A further argument is needed when their separations shrink.

The [joining step](OPE_RG_FUSION.md#3-the-product-at-the-joining-grid) replaces the entire pattern by one mark, retaining the correlations among its constituents. Given output weight $D$, use the polynomial estimates through $D+1$ and leave the last row in the error. [Section 11](#11-matching-testing-and-the-order-of-limits) shows how to turn the resulting decay into a bound on correlations. The order is fixed throughout this calculation.

## 1. Which construction is being used?

| Input | Operation used here | Scope |
|---|---|---|
| [C, Core](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13368) | Field change, inner Gaussian integration and the [density induction](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23673) | The operation is linear on an inserted numerator. Individual signed terms are not probability laws. |
| [S, Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5233) | Comparison of the two density histories, [sums over orders](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5476) and [stopped Wilson words](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5730) | The two-cutoff construction supplies comparison estimates for W. It does not give a derivative bound uniform in a new local polynomial degree. |
| [W, Wilson loops](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L957) | Choice of the original bare coupling, [line and corner factors](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L127) and [summable cutoff comparison](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4227) | A loop comes with a recorded level. The bounds for a fixed ensemble may depend on its geometry. |
| [I, Infinite volume](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966) | Positive straight kernels, [one-step logarithm](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2086), [scalar induction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3067), [open slots](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3220), [reflections](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3613) | This is the straight evolution used below, with the local choices specified by P. |
| [P, Polynomial fields](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L99) | Fixed-grid convergence, rooted estimates, equations of motion, calibrations, mixed products and the continuum limit | Its finite choices, controls and starting index can depend on the requested weight. |

There are two histories of the same bare integral. The original one fixes $g_0(K,\bar g)$ and the Wilson divisors. The straight history gives convenient conditional variables for the marked calculation. One cannot identify their intermediate link variables, or simply substitute the running coupling of W for the straight strength. The pressure comparison in P is needed for this reason.

Use $h_j=uL^{-j}$ and $M=L^n$. The letter $K$ denotes the microscopic cutoff and $\mathsf K$ below denotes the flat Hessian, called $K$ in P, Section 6. The index $j$ **decreases** as the grid coarsens. An ordinary step goes from $j+n$ to $j$. For $K-d$ divisible by $n$, $1\leq d\leq n$, the initial ratio is $L^d M$. Thus the first length ratio lies between $LM$ and $M^2$. Common endpoints have indices divisible by $n$. This accounts for all cutoff residues, by [P, lines 334–343](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L334).

For the OPE put $u=1$ when comparing powers. Let $\rho$ be the diameter scale, $b$ the observation cell size, $q$ the joining grid, and $j_b$ the actual cell stop. Use $f_D$ for a sufficiently fine fixed calibration end, and $N_*$ for the number of ordinary Taylor degrees retained in the estimate. At fixed $D$ the intended ordering for the calculation of a small cluster is
$$
 K>q\geq j_b\geq f_D\;,\qquad
 h_q\asymp_D\rho\;,\qquad h_{j_b}\asymp_D b\; .
 \tag{1}
$$
The comparison of isolated marks continues from $j_b$ down to $f_D$ on the cover. The actual array integral may stop already at $j_b$. For a large fixed $b$ one can use a smaller fixed interior cell to ensure this ordering. The comparability constants in (1) are important if $D$ varies.

## 2. The probability, observables and one exact step

At spacing $h_K$, on a finite torus, use the Haar probability on each independent positive link and the same Wilson action and coupling as in [P, line 74](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L74). With $\operatorname{tr}$ the prescribed normalised trace and one orientation per elementary face,
$$
 A(U)=\sum_p(1-\operatorname{Re}\operatorname{tr}U(\partial p))\;,\qquad
 d\mu_{K,T}(U)=Z_{K,T}^{-1}e^{-A(U)/g_0^2}\,dU\; .
$$
Here $dU$ is the product Haar measure. W's coupling window bounds $g_k^{-2}$ between affine functions of $K-k$ at fixed $\bar g$. All sources below multiply this particular probability. They do not vary the bare coupling.

For a simple admissible loop with character $\chi_\pi$ at recorded level $Q$ the W insertion is
$$
 w_{\pi,K}(C)=
 \frac{\chi_\pi(U(C))}
      {\prod_{l=1}^{K-j_Q}\kappa_l(C,\chi_\pi)}\; .
$$
The factors are numbers of the history. If using the small-loop reference division in [the OPE note](OPE_YM4.md#1-the-question), divide this expression once more by its mean on $T_0$. That is a prescribed scalar normalisation. It does not divide the entire joint correlation by its own expectation. For complex characters carry the complex factor and conjugate it on reflection. A change of recorded level retains the corresponding W conversion.

For a point label, work in the skew Lie algebra convention. The microscopic basis uses the projected imaginary parts of plaquettes and covariant differences with the necessary parallel transports. All colours are contracted in a common frame. A curvature has weight two and a derivative adds one. At each weight the radial gauge calculation of [P, lines 190–211](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L190) identifies the equation quotient with invariant polynomials on the homogeneous Maxwell coordinates. For a homogeneous potential of degree $l$ the independent coordinate has weight $l+1$. The particular solutions in the nonlinear recursion are polynomials of that same weight and contain at least two factors. The commutator terms are retained by this recursion. The equation convention removes equation multiples at separated points, not total derivatives or unspecified diagonal contacts.

The actual transition first produces a deterministic field $W$ from the old field and local seeds. A drift with small time $s$ supplies a mean, denoted $\widetilde Y_s(W)$ after the finite-range modification in P. Given these data the new links $V$ have density
$$
 k_x(W,V)= Z_{\rm ch}(x)^{-N_e}
       \exp\left(-\frac{x}{2s}\sum_e
              |\widetilde Y_{s,e}(W)-V_e|^2\right)
 \tag{2}
$$
relative to product Haar probability, with $N_e$ the number of output links and $x$ the incoming straight strength. Haar translation makes the integral on each link independent of its mean. Consequently $\int k_x(W,V)\,dV=1$ for every old field and seed. This is the exact reason the auxiliary transitions leave the original denominator intact.

In [P, lines 345–373](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L345) the logarithm of the displacement of the mean from $W$ is evaluated on a reflected neighbourhood of radius $R_j=\lceil C_M(1+\log(2+j))^2\rceil$. The sum of the omitted connected records costs $C_M e^{-c_M R_j}$, and the difference of the chord exponents costs $C_M x e^{-c_M R_j}$. The classical reference and its saddle are kept unchanged. This difference is an interaction in the expansion. Summing the physical neighbourhoods of earlier grids gives the dependence radius $C_M h_j(1+\log(2+j))^2$. This radius is used when a later retained test must miss a differentiated noise link. It is not the radius used to truncate the Taylor calculation in Section 6.

For point marks $F_i$ attach commuting variables with $z_i^2=0$. A Wilson loop can also be treated as a scalar after it has closed. Let $M_J(V)$ denote the conditional moment of the selected product given the retained data, with $M_\varnothing=1$. Before any zero-integral changes, the unnormalised density with selection $J$ is the unmarked pushforward density times $M_J$. For the next transition the tower formula is $M'_J=\mathbb E(M_J\mid V')$. In particular
$$
 M'_{12}-M'_1M'_2
  =\mathbb E(M_{12}-M_1 M_2\mid V')
        +\operatorname{Cov}(M_1,M_2\mid V')\; .
 \tag{3}
$$
Covariance here is bilinear for the formal sources. Even if the original insertions have disjoint support, replacing each by its own conditional mean at every step would drop the last term. The actual coefficient calculation retains it.

## 3. What is propagated through a rough region?

Keep one additional commuting square-zero variable $u_p$ per failure label. Let $B(V)$ be the set of failed tests on the present field. On a quotient $\Lambda$ with volume $V_\Lambda$ in grid units, the scalar and closed marked density, relative to Haar, has the following form before the final division by the partition function,
$$
 e^{V_\Lambda b_{\rm vac}-X\Pi H-\Pi P_{\rm lo}-v_\Lambda}
 [u_{B(V)}]\exp\left(
   \sum_{I\ne\varnothing}q^\Lambda_I u_I
   +\sum_{\substack{J\ne\varnothing\\ I}} H^\Lambda_{J,I}z_Ju_I
                  \right)\; .
 \tag{4}
$$
Here $\Pi$ projects the cover lists onto repeated data, $H$ is the classical reference, $P_{\rm lo}$ the lower ordinary scalar list, $v_\Lambda$ its finite correction and $q_I^\Lambda$ the scalar failure list including its finite correction. The unmarked vacuum is $b_{\rm vac}$. The products $u_I$ and $z_J$ use each label once and $u_\varnothing=1$. See [I, lines 2207–2229](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2207) and [P, lines 611–624](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L611). Repeated labels vanish in products even after projection to a quotient.

For example with one mark $z$ and one actual failure $p$, the coefficient after removing the ordinary scalar exponential is
$$
 [z u_p]\exp(q_p u_p+zH_{\varnothing}+zu_p H_p)
          =H_p+q_p H_{\varnothing}\; .
$$
It makes sense at $q_p=0$. Dividing by $q_p$ would lose this property. With no failures the marked single is read on the positive passing density. After adding zero integrals as in Section 7 this is the conditional representative **of the adjusted insertion**. The unadjusted conditional expectations need not coincide with it.

For a change of representative let the ordinary negative log increase by a sum of assignments $d_p$ over the actual failures, possibly with source parameters. Multiply each coefficient of the labelled logarithm with failure set $I$ by $\prod_{p\in I}\exp(d_p)$. In every term contributing to $[u_{B(V)}]$ the sets of labels form a disjoint partition of $B(V)$. The multiplier is exactly $\exp(\sum_{p\in B(V)}d_p)$, cancelling the ordinary change. This verifies both the sign and the use of each failure price once. When $d_p=z a_p$ the multiplier is just $1+z a_p$. The identity is on the full coefficient, including any other labels or path slots. A separate manipulation of conditional ratios on failed sets would not give it.

## 4. The scalar trajectory is fixed before varying a mark

At the step into grid $j$ put $x=X_{K,j+n}$ and $g=x^{-1/2}$. On the cover the raw unmarked negative log, with explicit reference and extensive terms removed, consists of the deterministic substitution of the ordinary input, the field-dependent Gaussian determinant and a remainder $E$. The labelled logarithm has its own remainder $G$. The bounds of [I, lines 3090–3101](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3090) at the enlarged weak norms are
$$
 \|E\|\leq C_M x^{-1/8}\;,\qquad
 \|G\|_{4\lambda x}\leq C_M e^{-c_M x}\; .
$$
The determinant here has the sign of $\tfrac{1}{2}\log\det$ of the rescaled precision in the negative log. It is fixed in a variation of lower lists. It is one of the terms used to update the scalar strength. It is not a separate factor to multiply a normalised local expectation a second time.

In the straight case extract the vacuum and the quadratic curvature coefficient, update $X_{K,j}=x+t_j$ with $|t_j|\leq C_M$, and put the remaining lower list back in the scalar ball. In [I, lines 3155–3172](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3155) the switch is to the common limiting regular continuation after the specified depth. It preserves the represented density with the mandatory compensations. The switch and the block ratio are chosen on the scalar history. A mark does not choose its own stopping time in this operation.

There are two separate comparisons here.

**Strength window.** Compare the extensive-constant-free number
$$
 \log Z_K(P)-L^{-4}\log Z_K(LP)
$$
for two compatible periods. Using the original prefix and then the straight one on these same partition functions, [P, lines 275–290](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L275) obtains
$$
 (1+j)(\log(2+j))^{-C}\leq X_{K,j}
       \leq(1+j)(\log(2+j))^C\; .
 \tag{5}
$$
The volume exponents in the combination of the two log masses are essential. A bound for either unnormalised mass alone would retain the large vacuum constant.

**Two cutoffs.** The equal-strength contraction in [I, lines 3212–3216](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3212) cannot be used as an equality of the strengths in two runs with different cutoffs. P fixes the cut and collar from $J=1+j$ rather than from the varied strength. In [P, lines 405–417](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L405) the displacement threshold is $h=J^{-2/5}$. For $J^{31/32}\leq x\leq J^{33/32}$ one has $xh^3\leq x^{-1/8}$ and $xh^2\geq J^{1/6}$. The first inequality controls the Taylor remainder and the second pays the large-displacement cost. Cauchy on a strength circle of radius proportional to $x$ gains $x^{-1}$ on differentiating the raw remainder at fixed data.

Let $d_{j+n}$ be the difference norm of the two lower cover lists and $l$ the shorter period in output cells. Use [P, lines 498–524](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L498), with some $\eta>0$ and $\vartheta<1$,
$$
 \begin{aligned}
 |\Delta t_j|&\leq C j^{-\eta}d_{j+n}
                         +Cj^{-1-\eta}|\Delta x|\;,\\
 d_j&\leq \vartheta d_{j+n}+Cj^{-1-\eta}|\Delta x|\;,\\
 \|\Delta v_j^\Gamma\|
     &\leq C\|\Delta v_{j+n}^\Gamma\|
              +Ce^{-cl}\big(d_{j+n}+j^{-1-\eta}|\Delta x|\big)\; .
 \end{aligned}
 \tag{6}
$$
In the last line $v^\Gamma$ collects both finite corrections. A contraction on the finite correction itself is unnecessary because the earlier periods in grid units grow geometrically. The inequality compares histories with all real choices and index sets held fixed along the parameter variation. It does not differentiate an indicator.

Here is why these estimates produce a limit at fixed fine grids. For $u_j=\operatorname{osc}_K X_{K,j}$ take suprema in the two cover estimates over earlier grids with weights $\omega^i$, $\vartheta<\omega<1$, as in [P, lines 571–595](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L571). Geometric summation bounds the cover-list oscillation by $Cj^{-1-\eta}u_j$ and the finite correction by $C_l j^{-1-\eta}u_j$. The derivative of the two-period mass difference in the strength is positive and of order $1/x$ on this interval. The pressure comparison therefore bounds $j^{-1}(\log j)^{-C}u_j$ by $O(j^{-2})+C_l j^{-1-\eta}u_j$. First absorb the second term, giving $u_j\to0$ at large $j$. Then $u_j\leq(1+Cj^{-1-\eta})u_{j+n}$ and the bounded infinite product imply $u_j=0$ at every sufficiently large fixed $j$. The resulting total variation convergence in [P, lines 597–602](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L597) applies on each fixed quotient. It is a statement about the scalar law. A family of inserted functions growing with the cutoff still needs the comparison in Section 9.

## 5. Raw integration of a distinguished insertion

A record contains its arguments, decisions, anchors, all labels and the paths connecting them. Its local bound is the supremum on the indicated mixed charts, with the real decisions fixed. A root is part of the support even for a constant. With $I$ the failure set of a record, the weights include $e^{k|A|+\lambda x|I|}$. One sums at the specified root for an isolated mark, or takes a supremum of the sum at each cell or path slot for incidence. The supremum over local arguments precedes these sums. Replacing the sum of local suprema by the supremum of a cancelling total would affect the next connected expansion.

The raw integration uses three distinct pieces of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2928).

1. Around the regular stationary field, pass to forest coordinates with log displacements $gz_e$. The real action comparison and the positive precision bound underlie the [local Gaussian estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2792). The full normalisation, the determinant and the ordinary deterministic evaluation are removed before estimating the remaining logarithm.
2. The [selection rule](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2950) records output failures and large displacements in declarations, including collars and conflicts. A lower record meeting several declarations must be evaluated on their union. Marking one constituent does not permit the discarding of its other contacts. The active Taylor differences have factors $g|z_e|$. On the other branches one uses the real gap and the paid paths to the declaration.
3. The [connected sums](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3039) retain the determining support and join only compatible selections. If $m$ is the number of old marked **occurrences**, the estimate [I, (A2)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2102) bounds the sum weighted by $(\alpha/g)^m$ and gives an extra exponential on nonempty output failure sets.

Why is the same estimate available for point labels? In [P, lines 642–666](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L642) choose one slot from each marked occurrence. These chosen slots in a nonzero product are distinct. If many displacements are at the same site $v$, the assigned distances still have bounded row sum, since the owners have bounded local multiplicity and
$$
 \sup_v\sum_e e^{-2c\,\operatorname{dist}(o(e),v)}
        \leq C_{M,c}\; .
$$
The inequality $u\leq C_\theta e^{\theta u^2}$ applied to the distance-weighted displacements leaves at most the allowed fraction of the Gaussian exponent. The contact region has only $O_M(|D_P|(1+\log(1/g))^4)$ nearby choices for a declaration of determining set $D_P$. Outside this region half the path exponential pays the inverse scaling of the marked variables. The raw bound for one input in rooted norm is consequently
$$
 \|\mathcal R_{\rm ord}F-\mathcal T_{\rm raw}F\|_+
    \leq C_M g\|F\|_{\rm in}\;,\qquad
 \|\mathcal R_{\rm fail}F\|_+
    \leq C_M e^{-c_M x}\|F\|_{\rm in}\; .
 \tag{7}
$$
Use [P, line 629](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L629) for this stronger single-root bound. A connected incoming occurrence with three labels still has $m=1$. Counting $g^3$ for it would invalidate a regrouping. For several roots the additional small factor is their separation in grid units.

**Improvement inside the integration.** The bound (7) is the absolute first-displacement estimate used in P. The [displacement proof](OPE_RG_DISPLACEMENT.md) retains the signs until integration on the free branch. It uses the [isolated action comparison](OPE_RG_DISPLACEMENT.md#the-isolated-real-comparison-used-in-the-second-bullet) for the remaining branch and the grid-dependent thresholds of P. In the resulting grouping the ordinary raw error is $O_M(g^2)$ and its first correction has remainder $O_M(g^4)$. [The connected calculation](OPE_RG_DISPLACEMENT.md#7-more-than-two-independently-supplied-marked-occurrences) gives the bound $C_{M,r}g^{2r-2}$ with a distance gain for $r\geq2$ independent occurrences. This is a statement about the raw marked variations with fixed scalar history.

## 6. The deterministic substitution and the full mark norm

The deterministic step carries an old reading to the stationary input in the common frame. The chart argument in [I, lines 3116–3127](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3116) counts a traversal of a connected support of size $l$. For an insertion at a specified root there are $O(1+l/M)$ free blocks and no sum over the $M^4$ possible old sites. The crude substitution bound for a record is at most $C_{M,i} b_A e^{k_i l/4}$ on the enlarged required output charts, as in [P, lines 668–677](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L668). The scalar family summed over sites has a different counting problem.

For concreteness, an affine curvature at one root is reduced by $M^{-2}$ at the linear level. A colour-contracted quadratic has reading $M^{-4}$, by the exact flux family in [I, lines 2051–2074](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2051). On a spatially summed family the $M^4$ would cancel that gain. A finite section of this quadratic reading uses the six plaquette components paired with their invariant colour metric. For a constant and a quadratic reading one obtains $(c,A)\mapsto(c,M^{-4}A)$ on the deterministic part. The top remainder proof at this degree uses the smooth frame and the common subtraction of [P, lines 728–739](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L728). Its fixed positive gain cannot simply be repeated with a spatial derivative of every desired order.

For larger weights one uses Taylor coefficients in nontree links and also a **whole mark** estimate. At a top level split the ordinary output into the sum of the differences between records and their repetitions outside a fold box, and the whole folded sum, as in [P, lines 1037–1044](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1037). The exterior differences have norm $C_M e^{-c_M R}$ times the input at fold radius $R$. The inside term on a passing box is one record with support cost $\exp(C_M(1+R)^4)$. This cost has a different origin from the log-displacement fold following (2). The latter compares the tails of two kernels and does not pay for an entire box at every old link.

At fixed inverse gain $e^a$ the [quantitative compactness calculation](OPE_RG_COMPACTNESS.md) gives one sufficient Taylor cutoff $N_*\leq\exp(C(1+a)^4)$ for this top deterministic estimate. The [stationary flux calculation](OPE_RG_JET_OBSTRUCTION.md) shows that if a factor $M^{-\alpha D}$ is demanded uniformly on the regular record ball with zero Taylor coefficients through $N_*$, one needs at least $\log(1+N_*)\geq c_\alpha D^{1/4}$. This test is killed by every input functional of these Taylor coefficients, so the finite adjustments computed from them do not affect it. The estimate is consistent with finite compactness. The [many-box extension](OPE_RG_RANK_OBSTRUCTION.md) also obstructs a uniform estimate with polynomial Taylor cutoff after fitting an arbitrary space of dimension $\dim\mathscr P_D$ in the regular supremum norm. This is distinct from the physical projection at the last step.

One must subsequently downweight the lower-to-higher moves, pay the return tails at level zero, assign the failing folds and use (7). For fixed $\epsilon$ this gives [P's estimate](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1022)
$$
 \|F'\|_{\rm lev}\leq
       \epsilon\|F\|_{\rm lev}
           +C_{\epsilon,M}\|\mathcal J_{\leq N_*}F\|\; .
 \tag{8}
$$
The equivalence of this new norm with the input norm, the sizes of the assignments and the required strength all depend on the choices before them. In particular $N_*$ here is not the maximum number of curvature factors in a polynomial through weight $D$.

For the actual isolated cover map, [the quadratic flow calculation](OPE_RG_QUADRATIC_FLOW.md) traces the two readings, lower level weights, ordinary return tails and failed-site compensation with the improved raw estimate. In the scaled quadratic row the first error is of order $X_i^{-1}$ and the error after computing that term is summable in the grid index.

## 7. Which terms can be removed by an equation of motion?

In tree gauge write $a_r(F)$ for the tensor of Taylor degree $r$ at identity. With the coordinate-order tree and $|e|=1+|e_-|_1$ the coefficient norm is
$$
 \|a_r\|_{E_{r,\kappa}}=
    \sum_{e_1,\ldots,e_r}e^{\kappa\max_i |e_i|}
                                  |a_r(e_1,\ldots,e_r)|\; .
$$
A based tree log is invariant up to the common colour frame at the root. The reading $\pi_{r,D}$ substitutes sampled linear Maxwell solutions, contracts in this frame and retains total engineering weight through $D$. The homogeneous radial potential of degree $l$ is multiplied by $M^{-l-1}$ under one ordinary limiting lift, by [P, lines 897–917](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L897). Therefore on the physical readings the dilation in weight $w$ is exactly $M^{-w}$. The full limiting deterministic step has additional terms from differentiating the nonlinear lift, which send lower ordinary degrees to higher ones.

For the diagonal in degree $r$, let $F_r=\ker\pi_{r,D}$. The finite adjustments in [P, lines 941–945](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L941) have form
$$
                 \langle U_{r-1}(y),\mathsf K\mathsf J y\rangle\; ,
$$
where $\mathsf J y$ is the potential with tree bonds zero and the vector polynomial has finite support and transforms in the required frame. These directions lie in $F_r$. One does not quotient by an arbitrary function vanishing on the chosen tests. Only the prescribed equation directions admit the following realisation in the actual integral.

At a step let $u(V)$ be the transported covariant polynomial vector and $k_x$ the conditional density (2). Write $\Pi_{\mathfrak g}$ for projection to the skew algebra. Define the invariant scalar
$$
 \mathcal N_u=
 -\frac{\operatorname{div}_V(k_x u)}{x k_x}
   =\frac{1}{s}\sum_e
      \langle u_e,\Pi_{\mathfrak g}(V_e\widetilde Y_{s,e}^{-1})\rangle
          -\frac{1}{x}\operatorname{div}u\; .
 \tag{9}
$$
For a real left variation $V_e\mapsto\exp(tA)V_e$ the derivative of $\tfrac12|V_e-\widetilde Y_{s,e}|^2$ is $\langle A,\Pi_{\mathfrak g}(V_e\widetilde Y_{s,e}^{-1})\rangle$. This checks the sign and the different factors $1/s$ and $1/x$. The mean is held fixed under this variation. Both $u_e$ and the projected product transform by the adjoint at the initial vertex. Haar divergence commutes with the corresponding site action. Hence (9) is an invariant scalar before the estimate.

At fixed old data, for any differentiable test $B$ of the new links one has
$$
 \int B\,\mathcal N_u\, k_x\,dV
      = x^{-1}\int\langle\nabla_V B,u\rangle\,k_x\,dV\; .
 \tag{10}
$$
For a test independent of the differentiated links the left side vanishes also for bounded measurable $B$, by integrating just those links. With several corrections expand a coefficient and integrate a latest one first after integrating any later empty transitions. All older observations are fixed. Other same-step corrections must miss these differentiated links in their **output dependence**, and later retained observations or exterior tests must miss them after their dependence regions have been pulled back. This is the precise reason for the margins of [P, lines 1000–1002](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1000) and [P, lines 1121–1131](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1121). If two such regions overlap, the right side of (10) need not be zero. No removal at a collision is justified this way.

At the regular stationary point, the inverse drift identity in [I, lines 1966–1972](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966) gives the leading scalar $\langle u(V),\nabla H(V)\rangle$. For a leading homogeneous vector of degree $r-1$ this starts at degree $r$ with precisely the required Hessian direction. In ordinary units the divergence costs $C_{M,u}/x$. The finite-range error costs $C_{M,u}e^{-c_M R_j}$. The remaining ordinary integrated error is bounded by $C_{M,u}j^{-\eta}$ for **fixed** $u$ according to [P, lines 1004–1016](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1004). Thus the size, degree and support of the selected $u$ must be counted in any uniform extension.

### What can be estimated uniformly on the limiting diagonal

The [flat dilation proof](OPE_FLAT_DILATION.md) first removes both the Bianchi and equation relations in the dual curl variables. It uses the exact sampled symbol, not just its leading quadratic term at zero momentum. The real interpolation and the four-ball estimate keep the exponential in the maximum endpoint distance. The [tree comparison](OPE_WEIGHT_BOUNDS.md#2-a-compensating-estimate-in-the-other-direction) gains $(C\kappa/r)^r$ on taking the $r$ curls of a dual solution. That gain compensates the $r$ strip lengths needed to take primitives. With the auxiliary physical space enlarged to weight $2D+1$, the [column lifting argument](OPE_WEIGHT_BOUNDS.md#5-fixed-word-length-for-every-output-weight) gives on $F_r$, for words of a fixed length $l$ and $k$ successive words,
$$
 \|\widetilde A_k\cdots\widetilde A_1|_{F_r}\|
                    \leq C^{D+1}M^{-kl(D+1)}\; .
 \tag{11}
$$
These $\widetilde A_i$ are the adjusted **linear diagonals**. The linear lift of a nearby column in the quotient can have small error even if an implementing vector polynomial is large. The proof bounds the corrected output in (11). It does not bound $C_{M,u}$ in (9)–(10) by the same number.

### The Gaussian change of coordinates

In units $g=x^{-1/2}$ use the coefficients $g^r a_r$. At the common limiting reference let $\Sigma$ be the full flat covariance on tree variables and write $\mathcal W_\Sigma P(v)=\mathbb E P(v+\phi)$ for Gaussian contraction of a polynomial with $\operatorname{Cov}\phi=\Sigma$. For the leading conditional Gaussian map $\mathcal L P(v)=\mathbb E_Z P(B_{\rm tr}v+Z)$, the covariance identity of [P, lines 2994–3007](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2994) gives
$$
 \mathcal W_\Sigma\mathcal L P(v)
                   =(\mathcal W_\Sigma P)(B_{\rm tr}v)\; .
$$
In these units the divergence in (9) is **of leading order** in degree $r-2$. It cancels the contraction of the Hessian leg with the controlling vector, as in [P, lines 3139–3145](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3139). The [Gaussian weight calculation](OPE_GAUSSIAN_WEIGHTS.md) uses the inverse Wick change on that vector to prescribe the desired degree without other leading Wick degrees. Composing at this leading level therefore costs one change at the beginning and one at the end.

The coefficient bound through ordinary input degree $m$ for those two changes costs at most $C^{m+1}m!$ at fixed losses of spatial exponent. If $m\leq D/2$ this is at most $C^{D+1}\sqrt{D!}$. Applying this last inequality to **all** terms of the analytic mark would require a separate estimate on degrees $m>D/2$. The compactness cutoff of (8) supplies no such reduction. Moreover in [P, Section 13.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1798) the common fluctuation units are used on a specified finite window of grids and the integrated map has an additional error. Equation (11) is not an estimate on a product of the perturbed maps.

[The signed displacement calculation](OPE_RG_SIGNED_GAUSSIAN.md) gives a bound simultaneous in the signed alternatives and the output weight on this leading Gaussian quotient. It sums the cross contractions and the translations of the remaining legs in the same generating function. It does not give a comparison with the full nonlinear iterates.

## 8. Tracking the physical subspace at fixed order

Fix $D$ and take the choices just discussed in the order of [P, lines 1085–1111](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1085). Let $p=\pi F$ be the full physical reading, including the constant, and $w(F)$ the norm of the complementary Taylor blocks together with a small multiple of the full level norm. On a centred ordinary step $T_i$ one needs
$$
 \begin{aligned}
 |\pi T_i F-\mathcal D\pi F|&\leq\epsilon\big(|\pi F|+w(F)\big)\;,\\
 w(T_iF)&\leq a\,w(F)+\epsilon|\pi F|\;,\qquad
                  \mathcal D|_w=M^{-w}I\; .
 \end{aligned}
 \tag{12}
$$
At finite initial depths use P's finite-depth readings until the switch. They keep the deterministic linear physical row exact on its own degree. In ordinary units order the remaining triangular estimates by increasing degree, downweighting the higher grades. In fluctuation units the leading off-diagonal Gaussian contractions go the other way. The two norm choices are estimates for different parts of the argument and are not interchangeable.

For the graph calculation suppose $\pi S_i=1$ and $w(S_i p)\leq B|p|$ for a section $S_i$. Set
$$
 D_i=\pi T_i S_i\;,\qquad S_{i+1}=T_i S_i D_i^{-1}\; .
$$
If the inverse of $\mathcal D$ costs at most $b=M^D$, put $\delta=b\epsilon(1+B)$. A Neumann series and (12) give, for $\delta<1$,
$$
 \|D_i^{-1}\|\leq\frac{b}{1-\delta}\;,\qquad
 w(S_{i+1}p)\leq(aB+\epsilon)\frac{b}{1-\delta}|p|\; .
 \tag{13}
$$
This $b$ is the inverse bound in this calculation only, distinct from the physical observation length in (1). Choose $a_1>a$ and $b_1>b$ with $a_1 b_1<1$ and take $\epsilon$ sufficiently small that the two bounds in (13) are at most $b_1$ and $B|p|$, respectively, and $a+B\epsilon\leq a_1$.

For an arbitrary single write $F_i=S_i p_i+e_i$ with $\pi e_i=0$. Then
$$
 p_{i+1}=D_i p_i+\pi T_i e_i\;,\qquad
 e_{i+1}=(1-S_{i+1}\pi)T_i e_i\; .
 \tag{14}
$$
In particular $w(e_{i+1})\leq a_1w(e_i)$. Comparing two sections at the same final reading costs at most $2B(a_1 b_1)^k$ after $k$ common steps. At a moving root P groups a fixed finite number of steps, includes the bounded translation in the physical matrix, and proves the corresponding estimates for all allowed displacement words at the chosen order, [P, lines 2482–2519](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2482).

The calculation requires an actual upper bound on $b\epsilon$ in the selected norms. For example $j^{-\eta}$ at an index $j$ of order $\log D$ multiplied by $M^D$ does not become small. That observation is about the insufficiency of this **estimate**. It is not a lower bound on the actual perturbation. In [the error budget](OPE_RG_ERROR_BUDGET.md) we give the version of (14) in which the actual projected map is used without first imposing a scalar smallness condition on every entry.

## 9. Fixing the physical fields and taking the continuum limit

A finite physical reading at the end of an adjusted trajectory is not an observable until it is related to the original measure. The reference calibration in [P, Sections 8–10](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1171) performs this step.

1. At a fixed sufficiently large end $f=f_D$, put $h=\log f$, choose a reference cube with $N\asymp h^8$ sites per side and take an interior slab of half-width $\lfloor N/3\rfloor$. For prescribed exterior links $W$ use the conditional integral of the original field or an earlier retained mark against the product of the last exterior chord densities. Divide by the same integral without the insertion. This denominator is positive and bounded away from zero at fixed $f$, by compactness and the last-noise formula [P, lines 1182–1193](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1182). The dependence radius $O_M(h^2)$ in end cells leaves room for all earlier differentiated links.
2. At zero exterior field, the linearised solutions from the exterior span the required homogeneous directions. The classical derivative matrix is triangular in degree, with diagonal the sampled physical readings to small error. Finite differences in the prescribed directions approximate these tests. In [P, lines 1260–1288](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1260) the small terms **above** the diagonal must be smaller than the reciprocal of a polynomial in $h$ bounding the triangular inverse. This is why plain entrywise convergence at an unspecified rate would not suffice. The choices are finite at fixed $D$.
3. Let $\mathcal C_K$ be the resulting averaged exterior map and $J_{\rm bare}$ the dimensionless column of microscopic covariant differences and plaquettes. For a homogeneous label of weight $d$ the physical prescription at its chosen end $f_d$ is
$$
 [P]_K=h_{f_d}^{-d}
       J_{\rm bare}(\mathcal C_K J_{\rm bare})^{-1}
                    (p+L_d p)\; .
 \tag{15}
$$
   The matrix $L_d$ implements the compatible lower-weight convention of [P, lines 1996–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1996), and the identity is fixed. The additional finite change for the tensor convention preserves the filtration. If a bare entry of weight $w$ is written in dimensionful units, its column carries $h_K^w$, as in [P, lines 1379–1389](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1379). A coefficient of a particular homogeneous Wick polynomial at a fine scale is not automatically its physical coefficient in (15).
4. For centres on a common retained grid, compare with the finite auxiliary polynomial $J_{\rm aux}$ on a sufficiently fine grid $p$ after the switch. The two families are matched by the same exterior map. Equations (13)–(14) give an error bounded by $C_f\theta^{(p-f)/n}$ at a common end, with $\theta=a_1 b_1<1$. Cross terms from earlier steps carry the exponentially growing separation in the earlier grid units. The closure of the estimate on finite quotients is [P, lines 1115–1131](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1115).
5. Telescope over the slots, never multiplying the two alternatives for one slot. The error is a finite sum of such geometric bounds, [P, lines 1413–1422](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1413). First remove the microscopic cutoff at fixed $p$ using the scalar convergence in Section 4, then increase $p$. Arbitrary positions use the independent cell placements and translation bounds of [P, Section 10.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1424), and moving roots when a contour obstructs a separate point cell. This proves the passage for each finite number of separated insertions under the estimates of P. Uniformity in their maximum weight is not used.

## 10. Wilson slots, period discrepancies and the scale of meeting

A Wilson loop of fixed physical length has too many microscopic bonds for a bound by the number of bonds times a fixed constant per step. The [open coefficient iteration of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3220) delays the trace until a whole cycle is filled. Each unfilled run has two endpoints. At the algebraic level, joining neighbouring pieces contracts the common endpoint and completing a cycle takes the normalised trace. Multiplication on disjoint labels costs at most one in the projective norm by [I, line 3240](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3240). The unclosed data are internal to the expansion. The observable and its scalar estimates keep the full endpoint contractions.

On a step, project the old interval labels into new bins. Fill the unused positions with the reference transport. Connect perturbations sharing a bin. The partition into connected components gives the whole-bin exponential of [I, lines 3317–3327](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3317). If $Q_b,Q_{bc}$ are the corresponding scalar perturbing values at identity and empty failures in a bin and an adjacent pair, put
$$
 f_b=1+Q_b\;,\qquad
 f_{bc}=f_b f_c+Q_{bc}\;,\qquad
 \alpha_b=f_b^{-1}\;,\qquad
 \beta_{bc}=(1+\alpha_b\alpha_c Q_{bc})^{-1}\; .
$$
In particular $\alpha_b\alpha_c\beta_{bc} f_{bc}=1$. One pays one singleton factor on each occupied bin and one adjacency factor for the selected adjacency, even if a bin is incident to two adjacencies. The point variables are deleted when choosing these numbers. The two connected sums for components and for used adjacency corrections retain the support of every perturbation. At an occupied bin the bound per incident support with a spare weight $e^{a|G|}$ is $\eta$. With $p\leq C|G|$ bins touched, the sum over children costs $e^{pL_k}$ at tree height $k$. When $2C\eta<a$, the induction $L_k\leq 2\eta$ closes. This estimate uses the charged supports, not the number of all partitions of the original path.

For the mixed logarithm follow [P, Section 19.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2574). A term involving a point and a contour has a connected support between them. At $i$ steps above the joining grid the distance in grid units is at least $c B M^i$, with the fixed $B$ chosen in the geometry. After division by the individual point units, the spare exponent gives $C e^{-c' B M^i}$. The ratios of the scalar units across a step cost at most $R_0^m$ for $m$ fixed point labels. In particular no estimate uniform in the physical distance has been used without rescaling that distance in grid units.

### A finite quotient has two kinds of error

A connection to a second group and a discrepancy of a **single group** between the cover and the quotient are different. Before grouping it is insufficient to bound just the former. For the latter use the representation of [the period comparison](OPE_PERIOD_COMPARISON.md#1-the-comparison-to-prove). Fix the scalar finite correction, the choices of the cover controls and the cover numerical divisions. Transport the projected cover lists and keep an extra weak marked list on the quotient. For a raw output at shorter period $\ell$ the required estimates have the form
$$
 E_{\rm raw}\leq C E_{\rm in}+C e^{-c\ell}\;,\qquad
 E_{\rm packed}\leq C' E_{\rm raw}+C'e^{-c'\ell}\; .
 \tag{16}
$$
Here $E$ is the weak error in the scaled incidence norm of that note. Short records have a unique lift near the common preimage of the pattern. Long records are paid by the spare exponent. The derivative for the extra weak list is taken in the enlarged raw ball and in the two packing sums with fixed numerical factors. The changes of the cover representatives are copied, including the compensation in (4). One must not send a truncated difference back through a preparation which required an exact weak identity.

The estimates in (16) for simultaneous path and scalar slots are the additional claim of [the period proof, Sections 3–4](OPE_PERIOD_COMPARISON.md#3-raw-integration-with-a-weak-error). In particular [I, line 3397](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397) by itself compares a bin or adjacent pair, not a newly grouped scalar product. Once (16) holds, the sum of propagated tails is bounded by $\sum_{i\geq0}C^{i+1}e^{-c M^i\ell}$, which is at most $C_1 e^{-c_1\ell}$ for sufficiently large terminal period. Restore the numerical conversion to the physical divisor once on each completed cycle. This is independent of the choice of terms made in the expansion of a different cycle.

### Closing the pattern

At fixed shape the number of remaining bonds on grid $q$ is bounded independently of the original cutoff. Close the selected cycles with their numerical factors in the exponential. For a pattern with constituent labels $I$, let $H_J(u)$ be the scalar logarithmic entries after this operation. Keep the failure algebra formal. A single new root for the whole product has reading
$$
 B_I(u)=[z_I]\exp\left(\sum_{\varnothing\ne J\subseteq I}
                         z_J H_J(u)\right)
       =\sum_{\mathcal P\in\operatorname{Part}(I)}
                   \prod_{J\in\mathcal P}H_J(u)\; .
 \tag{17}
$$
For three constituents this is the sum of the triple entry, the three pair-singleton products and the product of three singletons. For two constituents it is $H_{12}+H_1H_2$. The pair entry need not be small at the joining scale. The one new logarithm is obtained by retaining the empty and full selections in the exponential. For several groups one takes the logarithm again **after** simultaneous selection. A term joining new groups must still contain an old connection across them. This is proved with the norm and support cost in [the regrouping argument](OPE_REGROUPING.md).

For a one-scale input of point-weight sum $\sigma$ and reference-divided loops, the [incoming bound](OPE_RG_FUSION.md#2-cost-of-each-incoming-point) is $U=C_{D,\xi}\rho^{-\sigma-\xi}$. The point loss can be made arbitrarily small at fixed labels by the finite-word construction and the vanishing of its initial transient as $K\to\infty$ at fixed geometry. Numerical factors such as $q$ for a centred loop or $\rho^{-4}$ for a dimension-four measurement must be restored. For a nonhierarchical cluster use one joining operation. For several distance scales one needs the successive stages of [the multiscale note](OPE_MULTISCALE.md), keeping the signed selections at each stage.

## 11. Matching, testing and the order of limits

Starting with $B_I$ at $q$, write $k=(q-f_D)/n$ and $l=(q-j_b)/n$ for the ordinary steps to the fixed end and to the actual test stop. Allow a bounded end adjustment of indices. For the rate in (19), apply (12) at $D+1$ and include the last physical row in the complementary norm as in [the proof of (9)](OPE_RG_FUSION.md#keeping-the-last-physical-row-in-the-error). Use (14) with the propagated microscopic section through $D$ on this same scalar history. Choose the polynomial combination by matching its final reading through $D$ at $f_D$ to that of the group. For the signed difference the complementary part $e_i$ is unchanged and the final physical coordinate is zero. For $t_s=\pi T_s e_s$, solving backwards gives
$$
 p_i=-\sum_{s=i}^{k-1}D_i^{-1}\cdots D_s^{-1}t_s\;,\qquad
 |p_i|\leq\frac{C b_1}{1-a_1 b_1}\,a_1^i U\; .
 \tag{18}
$$
Indeed $|t_s|\leq C a_1^s U$ and the product has $s-i+1$ inverse factors. There is no $b_1^k$ in this estimate. The value at $i=0$ also bounds the **matched insertion itself at the join** by subtraction. This is important before propagating its earlier history or estimating a cross term containing the matched alternative.

At $j_b$ the terminal unit for the difference is $U a_1^l$. On the reflected array each cell chooses either the original group or the matched polynomial, with its sign. Those alternatives are never multiplied inside one cell. The period discrepancy and connections between copies satisfy the initial exponential bound in [the signed test](OPE_RG_FUSION.md#6-testing-the-difference-in-a-cell). At earlier steps choose geometric allowances covering the individual histories until the choices have joined. On the completely passing part the normalised marked entries multiply the actual positive scalar density. On failed data use the mandatory estimate and the lower passing mass. The sharpening in [the margin note, Section 5](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index) is needed if one wants the exponent of the loss in the grid index to be independent of $D$.

For a compatible cell of side $b$ on a torus of side $T$ use
$$
 \mathfrak n_{K,T,b}(F)=
       \left(\mathbb E_{K,T}\prod_c\vartheta_c F\right)^{(b/T)^4}\; ,
$$
with $\vartheta_c$ the alternating reflections and conjugations. The mixed chessboard inequality and shortening are [P, lines 1298–1318](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1298). Shortening to $2b$ leaves sixteen copies, hence a sixteenth root and the pressure factor $\exp(b^4(p_K(2b)-p_K(T)))$. For a fixed order the resulting estimate for the matched difference has the form
$$
 \mathfrak n_{K,T,b}(\text{difference})\leq
 C_D(2+j_b)^{C_D} U(\rho/b)^{D+1-\zeta}\; .
 \tag{19}
$$
Here the near-integer choice of rate is the refinement in [the fusion proof, Section 5](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d). The original rate in P gives $D+1/4$ with the same calculation. Formula (19) with the refined choice is still a **fixed-order** statement. With fixed $\epsilon>\xi+\zeta$ and $b$ bounded above, one may absorb the polynomial in $2+j_b$ into the remaining power of $\rho^{-1}$ at that order.

There are two ways to finish the comparison.

* For the asymptotic expansion, test the **cutoff** difference against the finite dual polynomial list at the reference separation. The corresponding Gram matrix tends to the identity in the orthonormal basis. Its inverse is bounded at late cutoffs. This gives both boundedness of the matched coordinates at fixed geometry and the error for the [measured coefficients](OPE_YM4.md#4-deducing-the-ope-from-the-local-estimate). The same coefficients then work on every allowed period.
* For a bound in one reflection space take the two reflected copies of the difference. The mixed cell inequality bounds their squared norm by the product of the two cell bounds. Use best approximation in the finite-dimensional physical space of that state. The Gram minimisation can be performed before the cutoff limit, as shown in [the error budget](OPE_RG_ERROR_BUDGET.md). No bound on the norm of a particular change of basis is then necessary in this last step.

In the first comparison take the microscopic limit at each fixed geometry, then the prescribed periodic limit if applicable, and finally shrink the pattern at fixed order. Positivity is used for the original probability in the reflection comparison. No sign is assigned to a term of the marked logarithm.

### Worked step for two quadratic insertions

Take two fixed linear closed currents on the flat grid, in the same parallel frame, and their centred colour squares. They can be elementary curl coordinates or boundary circulations of separated squares. The following is a calculation at the leading Gaussian step of Section 7. All self-pairings are on the grid. No continuum variance is assigned to a point field or a sharp line.

Write the two linear readings as $Y_i=m_i+Z_i$, with $m_i$ the lifted coarse linear reading and $Z_i$ the conditional fluctuation, for $i=1,2$. For each colour the two-by-two covariance matrices of $m$ and $Z$ are $B$ and $C$ respectively. The two families are independent, and the covariance of $Y$ is $B+C$. Put $d_G=\dim\mathfrak g$ and use the two invariant insertions
$$
 O_i=|Y_i|^2-d_G(B_{ii}+C_{ii})\;,\qquad
 \overline O_i=|m_i|^2-d_G B_{ii}\; .
$$
At the fixed coarse field the single readings are $\overline O_i$. For the pair the exact conditional calculation gives
$$
 \mathbb E_Z(O_1O_2)
   =\overline O_1\,\overline O_2
                  +4 C_{12}(m_1\cdot m_2)+2d_G C_{12}^2\; .
$$
Indeed the two linear fluctuation terms are $2m_i\cdot Z_i$. Their contraction gives the middle term. There are two cross contractions of the two centred quadratic fluctuations, with one common colour sum. The mixed odd moments vanish. These last two terms together are the new connected reading of this Gaussian step when no earlier connected term was present.

On integrating the coarse field the three terms give respectively
$$
 2d_G B_{12}^2\;,\qquad
 4d_G B_{12}C_{12}\;,\qquad
 2d_G C_{12}^2\; .
$$
The total is $2d_G(B_{12}+C_{12})^2$, as it must be before blocking. This is an explicit check of (3) and (17). It also checks the factor two in the centred-square limit of [P, line 1628](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1628). In the interacting calculation the conditional mark is a function of the retained links with the full failure algebra. The Gaussian expression cannot replace that mark at a fixed physical scale.

## 12. What must be uniform for convergence?

To identify the sum of the infinite series at **fixed positive diameter** one needs more. The new [deterministic estimates](OPE_RG_COMPACTNESS.md), [lower bound on the Taylor cutoff](OPE_RG_JET_OBSTRUCTION.md), [test after finite-dimensional subtraction](OPE_RG_RANK_OBSTRUCTION.md) and [error budget](OPE_RG_ERROR_BUDGET.md) describe the issue.

For the fixed-separation question, [the signed pair calculation](OPE_RG_SIGNED_PAIR.md) now follows the prescribed short-gap alternatives through the free displacement, declaration, walk and logarithm estimates. It gives a bound on the connections made before the pair is joined, including their propagation through the remaining integrations and the final scalar mass. [The remaining terms](OPE_RG_SIGNED_PAIR.md#5-the-remaining-estimate-on-the-interacting-trajectory) have an exact representation in terms of the first two marked variations on the actual quotient.

[The changing-unit calculation](OPE_RG_CHANGING_UNITS.md) now compares the nonlinear step to the Gaussian step on all fixed Taylor degrees, including the leading contribution of the divergence in an equation correction. For a physical measurement, [the exterior seminorm](OPE_RG_EXTERIOR_TEST.md) controls the signed alternative sum without passing through an absolute bound on its coefficients. [The patch argument](OPE_RG_FIXED_PATCH.md) uses the unscaled graph estimate of P to approximate arbitrary power-bounded local observables. [The conditional witness](OPE_RG_CONDITIONAL_WITNESS.md) states what remains for full convergence.

[Section 21 of the companion note](OPE_CONVERGENCE.md#21-how-the-patch-diameter-affects-convergence) collects the subsequent results for several retained patches, the [strength increment on the straight grids](OPE_RG_STRAIGHT_STRENGTH.md) and the [power-eight endpoint](OPE_RG_POWER_EIGHT.md) for signed analytic inputs.

[Section 22](OPE_CONVERGENCE.md#22-real-patch-data-signed-sums-and-several-gaps) adds the [short-distance reading](OPE_RG_SHORT_READING.md) on the actual retained law, its [joint density comparison](OPE_RG_REAL_PATCHES.md) and the [cost threshold for several gaps](OPE_RG_MULTIGAP_RATE.md).

The issue here is convergence using the ordinary filtration of P. For the particular signed combinations of physical derivatives in [the one-gap test](OPE_GAP_SUPPORT.md#5-one-gap-and-derivatives-of-one-input-field), the [symmetric interval estimate](OPE_DERIVATIVE_ORIENTATION.md#3-what-finite-subtraction-can-achieve-on-the-reversed-side) exhibits a loss even after any fixed weight subtraction, subject to the fixed-window Gram comparison. The [ordered convergence proof](OPE_FILTERED_PRODUCTS.md) keeps a positive exterior margin and gives an expansion with additional local fields. It does not give the uniform marked estimates considered below.

For the exact four-point question consider $F_A(pe_0)F_B((p+t)e_0)$ at one fixed positive $p$, with $t$ tending to zero for the analytic test. In the window $t\asymp1/D$ at fixed joining ratios the available number of ordinary steps between the separation and the observation scale is of order $\log D$. The physical block in (13) can have inverse of order $M^D$. These are very different scales.

| Operation | What the construction controls | Additional information needed at increasing order |
|---|---|---|
| Scalar trajectory | Same denominator, strength window and convergence at a fixed stop | Constants for selected marked operations still depend on their radii and supports. |
| Raw marks | (7) in enlarged local norms | A relative estimate on the directions which feed back into the high-weight sector. |
| Linear equation adjustment | (11) for products of the adjusted flat diagonals | Size and range of the actual vector polynomials realising those adjustments. |
| Analytic remainder | (8) for every fixed target | A bound on the part of the actual trajectory beyond the controlled jets. The whole-ball strategy has the obstruction (3) of the [stationary-field test](OPE_RG_JET_OBSTRUCTION.md#1-the-claim-and-its-scope). |
| Gaussian contractions | Exact leading identity in Wick coordinates | Uniform bounds on the non-Gaussian terms and on the incoming high-degree tail. |
| Section and inverse | (13)–(18) with the weight fixed first | Control of the product of projected maps in compatible norms at the actual strengths. |
| Multiple marks and periods | (16) and the signed regrouping at fixed rates | Dependence of all costs on the scale of separation, including the exponential decay rate in the connecting distance. |
| Physical projection | A positive finite Gram test at every weight | An error small enough to force saturation, not merely an absolutely convergent projected series. |

The first unresolved issue for the direct use of (11) in the physical recursion is the passage from the limiting diagonals to the full norms of the interacting marked family. In particular, an estimate on ordinary polynomial degrees at most $D/2$ cannot be inserted in (8) as though those were all the degrees of an analytic mark. The [two-margin energy test](OPE_RESIDUAL_ENERGY.md) is another route which does not require the uniform whole-ball estimate.
