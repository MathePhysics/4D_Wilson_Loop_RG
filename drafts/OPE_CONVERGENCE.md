# Convergence at fixed separation and related limits for YM₄

These are separate investigations following [the asymptotic OPE](OPE_YM4.md). Sections 1–9 and equations (1)–(11) are in that note. We retain the numbering here to preserve citations. The asymptotic expansion uses none of the completeness criteria below.

The ordinary series in (12) sums to a projection in the same reflection space. Its identification with every fixed-separation correlation of the given observable remains open. Results for enlarged families of fields, or with a shrinking observation distance, have their own hypotheses.

**Fixed separation.** There is a separate [convergence theorem in the reflection space](OPE_FIXED_SEPARATION.md#4-a-fixed-separation-ope-theorem). For opposite lists the scalar series with the coefficients of (6) converges absolutely to a projected correlation. It gives the full answer with a geometric tail when one side contains a single ordinary point field. In particular the other side can contain several loops. For arbitrary products on both sides there is an explicit possible deficit. The theorem uses the same state and reflection pairing for the basis and the correlation. If one retains several distinct output positions, [an exact expansion with a geometric tail](OPE_SEVERAL_POINTS.md) holds for any finite polynomial product opposite a Wilson or mixed list. In infinite volume those positions can approach a common point as the weight cut increases.

**Convergence at one spacetime point with additional fields.** In infinite volume [Section 19](#19-a-convergent-expansion-with-additional-local-fields) gives a norm-convergent expansion with positive exterior time margins, using local composites with infinitely many relative derivatives. It applies to separated polynomial inputs of any finite length. Spatial Wilson loops can also be brought to a common centre with their sizes retained. Whether the ordinary single polynomial labels already suffice remains open.

**Interacting estimates and the open problem.** [Section 20](#20-the-physical-norm-of-the-signed-mark-and-ordinary-local-trials) gives the fixed-weight iteration, a norm that retains the displacement cancellation, and the ordinary single-field estimate for arbitrary functions of a fixed patch with a power bound on their mean absolute size.

**Separated retained patches.** [Section 21](#21-how-the-patch-diameter-affects-convergence) compares the ordinary single-field error for two shrinking geometries. It includes a convergence bound for signed analytic inputs through power eight and an exact rate criterion for the unrestricted question.

**Real observations and cancellation.** [Section 22](#22-real-patch-data-signed-sums-and-several-gaps) treats the mean absolute size of the whole signed sum, the case of a fixed number of coalescing alternatives, and the cost of detecting a missing component of the ordinary expansion.

**Joint ultraviolet limit.** When the reflection margin shrinks with the pattern, [Section 11](#11-single-point-saturation-in-the-joint-ultraviolet-limit) gives a proposed relative estimate with a **single** output position. The [limiting weight contributions](OPE_UV_COEFFICIENTS.md) can be computed for polynomial and Wilson products.

**Relative error.** [Section 12](#12-relative-error-as-the-reflection-margin-varies) treats a shrinking pattern whose distance to the mirror can range from its own scale up to a fixed physical distance. It includes two versions with individual Wilson loops as the output.

**Growth in the weight.** [Section 13](#13-increasing-the-output-weight-at-fixed-separation) gives new bounds for the flat and leading Gaussian maps, explains the loss in passing to the interacting step, and gives a separate test using the energy of the residual at fixed separation.

**Detailed RG argument.** For the fixed-separation question, [the signed pair inside the interacting iteration](OPE_RG_SIGNED_PAIR.md) treats the original logarithmic coefficients, including new failures and the terminal scalar integral. Start with [the full construction](OPE_RG_CONSTRUCTION.md) for the connection between the four main manuscripts, P and the proposed OPE. [Section 14](#14-the-interacting-rg-construction-and-the-taylor-cutoff) summarises the quantitative compactness calculation, its limitations on general analytic records and a sufficient bound on the physical error.

**Detection by single fields.** [Section 15](#15-what-one-field-detects-at-fixed-separation) treats arbitrary finite linear combinations and distinguishes finite rank from completeness. It gives an equivalent criterion using fractions of squared norm recovered at successive weights.

**Increasing weight.** [Section 16](#16-conditioning-when-the-first-point-approaches-the-mirror) treats the small eigenvalues of the finite Gram comparison. [Section 17](#17-leading-coefficients-in-the-fixed-physical-calibration) gives the proposed leading coefficients in the original calibration. [Section 18](#18-a-test-on-prescribed-signed-products-at-short-gaps) gives a support criterion using only the positive-energy representation and fixed-label bounds. [Equation (29)](OPE_UNIVERSAL_MARK.md#3-exact-reduction-to-the-ordinary-gram-minimisation) below reduces ordinary completeness to one prescribed sequence of polynomial marks.

## 10. The infinite series at fixed separation

Use the reference torus and the mirror $t\mapsto u-t$ in the direction of (5), putting the expansion centre at zero. Suppose $X$ and $Y$ are lists with positive margins in opposite open halves, with $X$ in the half containing zero. In the Hilbert space of this reflection let $P$ project onto the closed span of all single-point fields at zero, including the identity. Then
$$
 S^{(0)}(XY)=\sum_i C_X^i S^{(0)}(\Phi_i(0)Y)
       +\langle(1-P)[\Theta Y],(1-P)[X]\rangle_* .
 \tag{12}
$$
The series is absolutely convergent by Bessel's inequality. [The proof for translated fields](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail) gives a vanishing last term and an absolute series tail $O(e^{-cD})$ after weight $D$ for a single fixed polynomial field on either side. It uses the analytic reflected two-point kernel of that label and physical differentiation, with no fixed-order OPE input. The same result holds in a common periodic infinite-volume limit **upon using that limit for the orthonormalisation and the coefficient tests**.

For general products the [deficit formula](OPE_FIXED_SEPARATION.md#5-the-remaining-term-for-general-products) reduces the problem to saturation of a nonnegative sum. Under (4) the norm of the possible missing component of a shrinking list decays faster than every fixed power. In the infinite-volume reflection representation the [four-point criterion](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) is equivalent to exact identification for every finite polynomial product. It is open whether that criterion holds.

The [time-axis argument](OPE_PAIR_CRITERION.md) shows that one fixed pair of positions suffices if all labels are used. It also gives a sufficient growth estimate for the finite Gram remainders. The [four-point example](OPE_FLAT_DEFICIT.md) shows how a strictly positive deficit of a restricted Wick polynomial family can evade every fixed power bound. It is separate from the Yang–Mills problem.

For a [Wilson interval](OPE_WILSON_INTERVALS.md), membership of its vacuum vector in the closed span of polynomial products implies preservation of that span by the whole operator. Thus under the polynomial four-point identity the single test $\Delta_*(L)=0$ suffices for adding that interval to arbitrary ordered compositions. Whether the test holds for general native contours remains open.

A second expansion uses P and I and keeps $m$ distinct output points for $m$ polynomial inputs. In the periodic infinite-volume limit, [the bound for coalescing output positions](OPE_SEVERAL_POINTS.md#3-a-bound-uniform-as-the-output-positions-come-together) gives, for spacing $b$, fixed input labels of total weight $\sigma$, compact separated configurations and $D\geq \sigma$,
$$
 \|(1-P_{m,D}(b))[X]\|
     \leq C b^{-\sigma-m}\exp\big(-c(D-\sigma+1)b\big)\; .
 \tag{13}
$$
Here $P_{m,D}(b)$ projects onto products at the $m$ output points on a time axis through total weight $D$. Taking $b=D^{-\alpha}$ with $0<\alpha<1$ gives a stretched exponential rate. Even $b=A\log(D)/D$ suffices for any prescribed inverse power of $D$ if $A$ is chosen large enough. Pairing against an arbitrary admissible opposite list costs its reflected norm. Equation (13) uses a different finite basis at each spacing. It gives no estimate at $b=0$.

The [mixed version](OPE_SEVERAL_POINTS.md#5-a-mixed-expansion-with-wilson-loops-on-both-sides) permits Wilson loop insertions on both sides of the reflection. It keeps a fixed Wilson list in the output and expands the points lying later than its interval. The argument with a spatial cut also covers points on the far side of a spatial plane from that list, with arbitrary positive times.

## 11. Single-point saturation in the joint ultraviolet limit

There is a regime where the relative deficit can be controlled even with many insertions on both sides. In a periodic infinite-volume limit put the reflection plane at time zero. Shrink a compact separated pattern and its distance from the mirror in the same units $a_q=uL^{-q}$. Keep the scaled pattern strictly inside the positive half. Use any fixed number of physical polynomial fields of bounded input weights and any fixed number of centred admissible native Wilson loop insertions of fixed polygonal shapes, with the normalisation in [the joint calculation](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule). Write $X(q)$ for their product. Use nonzero individual fields and keep all point and contour distances positive in scaling units.

For $y=a e_0$ with $a>0$ let $P_{D,q}$ project onto single fields through weight $D$ at $a_q y$, including the vacuum. Take $a=1$ for the grid measurements. For every $\rho<1$ strictly larger than the maximum of $|z-y|/|z+y|$ over the points and the curves in scaling coordinates, the [ultraviolet projection argument](OPE_UV_PROJECTION.md#1-reflection-and-statement) gives
$$
 \limsup_{q\to\infty}
 \frac{\|(1-P_{D,q})[X(q)]\|}{\|[X(q)]\|}
       \leq C_\rho \rho^D\; .
 \tag{14}
$$
The denominator is the norm of the product. In particular the relative error tends to zero for any $D(q)\to\infty$, by first fixing the order and then using monotonicity. The same conclusion holds for the full relative deficit $\Delta_*(X(q))/\|[X(q)]\|^2$. It permits ordinary nonzero continuum polynomials with their original finite parts. For convergence of the coefficients themselves one chooses the scaling rows of [the joint moment note](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop).

The proposed proof extends the reflected array argument of P to [any fixed finite moment](OPE_UV_MOMENTS.md#5-the-last-integral-for-any-fixed-moment). The additional steps to check are the [extraction with growing numbers of contour slots](OPE_UV_EXTRACTION.md) and, for nonaligned mixed positions, the [scaled moving-word estimate](OPE_UV_MOVING_POINTS.md#1-a-bound-in-terms-of-the-unknown-terminal-readings). They do not require the cluster estimate (4). The [limiting coefficients](OPE_UV_COEFFICIENTS.md) are determined by a Maxwell Wick calculation in ball coordinates. It gives an explicit generating function for the weight contributions, including the [weight-four projection of a centred Wilson loop](OPE_UV_COEFFICIENTS.md#4-a-centred-wilson-loop-insertion-through-weight-four).

The reflection margin here tends to zero. The finite-weight projections vary with that margin. Equation (14) does not set the fixed-geometry deficit in (12) to zero or bound the finite-order RG constants as the weight tends to infinity.

## 12. Relative error as the reflection margin varies

Use the compact pattern bounds of Section 11 and normalise each point factor by its individual reflection norm at the initial margin. Use the centred loop normalisation of that section, or the original divided characters. Write $r=L^{-q}$ in units $u=1$. Denote the product vector by $v_q(1)$, with base point $re_0$. Translate the whole input forward by $(s-1)r$ to obtain $v_q(s)$, with expansion point $sr e_0$. Let $P_D(t)$ project onto single fields through $D$ at $te_0$ in the same infinite-volume state.

The [margin comparison](OPE_MARGIN_TRANSFER.md) gives the following proposed extension of (14). For a fixed upper margin $b_0>0$ and **any** $D(q)\to\infty$,
$$
 \lim_{q\to\infty}\sup_{1\leq s\leq b_0/r}
  \frac{\|(1-P_{D(q)}(sr))v_q(s)\|}{\|v_q(s)\|}=0\; .
 \tag{15}
$$
For fixed $0<b\leq b_0$ there is a finite input-dependent $D_0$ such that for every fixed $D\geq D_0$,
$$
 \frac{\|(1-P_D(b))v_q(b/r)\|}{\|v_q(b/r)\|}
       \leq C_{b,D}r^{D-D_0+1/8}\; .
 \tag{16}
$$
These relative estimates are unchanged by scalar normalisations of the individual factors. No uniform lower bound is claimed for arbitrary cancellations among different products.

The proof keeps the [finite-grid Gaussian expression over an increasing time interval](OPE_MARGIN_TRANSFER.md#2-comparing-with-the-last-gaussian-on-a-longer-time-interval) and tests its analytic expansion in the inverse translation distance. This gives a lower bound before the [finite-dimensional propagation](OPE_MARGIN_TRANSFER.md#6-propagating-a-lower-bound-outwards). For that propagation the exponent of the scale-index loss in [the marked remainder](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index) must be independent of the output weight. Unlike (14), this part uses the proposed cluster estimate, including its period comparison.

### Individual Wilson loops as the output

In the geometry of (14) the [alternating contour calculation](OPE_UV_SINGLE_LOOPS.md) gives approximants by sums of individual simple Wilson loops and the identity, with relative norm error tending to zero. Their supports can lie in a ball of radius $o(r)$ about a prescribed point of the scaled positive half, interpreted in physical coordinates. In the limiting invariant Maxwell space their closed span in any such open region is the entire invariant space. For the defining representation of $SU(N)$, $n\geq2$ input curvature legs require [at most $2n-2$ varying places on each contour](OPE_UV_SINGLE_LOOPS.md#4-the-bound-for-the-defining-representation-of-sun). More precisely the bound $n+2(\lfloor n/2\rfloor-1)$ is sharp for spanning the limiting invariant sectors through $n$ when $n\leq N$, by the [matrix-unit test](OPE_UV_SINGLE_LOOPS.md#sharpness-when-the-matrix-size-is-at-least-the-number-of-legs). It does not bound the number of templates at a given accuracy. The layouts require the contour class in P, in particular more than square-only data.

At a fixed reflection margin, combining (16) with the [higher-order contour reconstruction](OPE_MARGIN_TRANSFER.md#7-fixed-margin-outputs-with-individual-wilson-loops) instead gives relative error $O_{b,M}(r^M)$ with a finite menu for each prescribed $M$. In every case here the **input diameter tends to zero**. A fixed positive diameter at infinite output weight remains the separate question in Section 10.

## 13. Increasing the output weight at fixed separation

For the [short-time test](OPE_PAIR_CRITERION.md#4-a-criterion-using-the-finite-gram-remainders), one sufficient estimate on the window $1/(2D)\leq t\leq1/D$ is that the $D$th root of the finite Gram error tends to zero along a subsequence. The following calculations isolate several costs in trying to obtain that estimate.

**Linear evolution.** On the curl quotient by the Bianchi and flat equation relations, [the interpolation proof](OPE_FLAT_DILATION.md) identifies the dual arrays of small exponential growth with samples of entire Maxwell solutions. One step acts by dilation. The [tree comparison](OPE_WEIGHT_BOUNDS.md#2-a-compensating-estimate-in-the-other-direction) gains $(C\kappa/r)^r$ on taking the $r$ curls of a dual tree solution in the maximum-distance exponent $\kappa$. This compensates for the cost of restoring the tree primitives. In this section $r$ denotes ordinary Taylor degree.

The [finite-control argument](OPE_WEIGHT_BOUNDS.md#5-fixed-word-length-for-every-output-weight) keeps auxiliary readings through $2D+1$ while seeking a gap after $D$. It gives a word length $l$ independent of $D$ and $r$. For any $j$ such adjusted words acting on the raw flat diagonal in the kernel of the reading through $D$ it gives the bound
$$
 \big\|\widetilde A_{W_j}\cdots\widetilde A_{W_1}
                \big|_{\ker\pi_{r,D}}\big\|
       \leq C^{D+1}M^{-jl(D+1)}\; .
 \tag{17}
$$
The finite controls may depend on $D,r$ and the word. Their action after cancellation and their implementation in the original marked norm are different estimates.

**Gaussian contractions.** The [leading Gaussian calculation](OPE_GAUSSIAN_WEIGHTS.md) chooses the lower terms of a controlling vector by the inverse Wick change. This gives (17) in the Wick coordinates of the whole leading polynomial, with one coordinate change at each end of the sequence. In the original ordinary degree sum, on inputs of degree at most $\lfloor D/2\rfloor$ these changes together cost at most $C^{D+1}\sqrt{D!}$ for fixed exponent losses. A general analytic mark is not confined to that range of ordinary degrees.

**Interacting evolution.** In [P, line 3176](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3176) the proof for a fixed weight asks that the absolute perturbation of the physical row remain small after multiplication by an inverse of order $M^D$. At a separation of order $1/D$ the joining index is of order $\log D$ for a fixed ratio of the separation to the mesh. Even a bound $C j^{-c}$ at grid index $j$ with $C,c$ independent of $D$ would not meet this particular smallness test there. The estimate in P is only at fixed $D$. The cost of the controlling polynomials in the nonlinear step, the high Taylor remainder and the terms coupling different ordinary degrees remain to be controlled. Formula (17) does not give the required error bound for the full marked probability.

**An alternative test at two margins.** Fix the input itself. Let $r_D(s)$ be its residual after orthogonal projection through $D$, with the input and expansion point translated together to margin $s$. For $0<s_0<s_1$ inside the admissible interval, provided the finite errors are nonzero, [the energy identity](OPE_RESIDUAL_ENERGY.md#2-the-energy-identity) is
$$
 \int_{s_0}^{s_1}\frac{\|H^{1/2}r_D(s)\|^2}{\|r_D(s)\|^2}\,ds
     =\log\frac{\|r_D(s_0)\|}{\|r_D(s_1)\|}\; .
 \tag{18}
$$
Unboundedness along a subsequence is sufficient for exact identification of the OPE for that input. Another sufficient test is that reoptimising the coefficients at $s_1$ removes a positive fraction of the squared error transported from $s_0$, along a subsequence. The [two finite Gram systems](OPE_RESIDUAL_ENERGY.md#3-a-test-with-just-two-finite-gram-systems) determine this fraction. Both tests hold for the translated bilinear calculated in the Maxwell limit. They are open for a general pair in the interacting theory.

## 14. The interacting RG construction and the Taylor cutoff

The [step-by-step construction](OPE_RG_CONSTRUCTION.md) follows the original probability through the scalar history, the logarithm of the marked density, the deterministic and Gaussian parts of the update, the exact noise corrections, the physical section, Wilson-loop closure and the final array. Three conclusions affect an attempt at convergence.

### The whole analytic mark

The Taylor cutoff $N_*$ in [P, Lemma 7.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1022) must be distinguished from both $D$ and the number of legs of an output monomial. On the regular top-level ball let $b_n$ be the supremum of the deterministic output value on passing fields over unit records with zero Taylor coefficients through ordinary degree $n$. For sufficiently small fixed chart data the [quantitative compactness argument](OPE_RG_COMPACTNESS.md#3-propagating-smallness-on-a-real-weak-box) and [stationary-field construction](OPE_RG_JET_OBSTRUCTION.md) give
$$
 c\exp\big(-C(1+\log(n+1))^4\big)
                  \leq b_n\leq C(n+1)^{-c'}\; .
 \tag{19}
$$
The lower bound uses a gauge-invariant four-form whose integral on a box has imaginary part at most a constant times its boundary volume in the complex chart, but a nonzero volume density on a real stationary flux field. Thus one can suppress many Taylor coefficients at identity while retaining a substantial value on that field. Even for one step, a uniform factor $M^{-\alpha D}$ for the full zero-jet class requires $\log(1+N_*)\gtrsim D^{1/4}$. The [upper estimate in the stored norm](OPE_RG_COMPACTNESS.md#4-the-stored-complex-chart) gives one sufficient choice $\log(1+N_*)=O((1+D)^4)$ for the deterministic folded part. The fixed-order compactness argument remains consistent with both estimates.

The [finite-dimensional subtraction test](OPE_RG_RANK_OBSTRUCTION.md) allows an arbitrary output space of dimension $\dim\mathscr P_D$. Independent boxes with either signalled or zero flux give a lower bound of order $\exp(-C D^{3/4}(1+\log(D+2)+\log(n+2))^4)$ on the worst uniform error in the deterministic supremum norm. There is an analogous ordinary $L^p$ bound on the retained field. **These tests do not show a positive physical OPE deficit.** Their input functions depend on the order. A conditional mean on a mirror can have much smaller norm, and the actual trajectories of a fixed finite family of insertions may occupy a much smaller class.

### The quantity that would suffice

At finite cutoff the Gram minimisation can use the span of the microscopic columns before applying their invertible numerical calibration. The [conditional covariance identity](OPE_RG_ERROR_BUDGET.md#2-exactly-where-a-connection-across-the-mirror-is-created) gives an exact decomposition of the squared reflected error into a terminal product and the covariances introduced through the successive steps. The covariances are signed and include the effect of the current zero-integral corrections. The [physical section calculation](OPE_RG_ERROR_BUDGET.md#3-the-complementary-map-of-a-physical-section) distinguishes the forward product controlling the end error from the inverse factors needed in the earlier histories.

There is also a refinement of the time-axis criterion. For $b\geq a>0$ let $E_D(b,t)$ be the reflection norm of the error for a pair at times $b,b+t$, after its best projection onto single fields at time $b$ through weight $D$. For fixed $\sigma$ a sufficient condition for saturation on this pair is
$$
 \inf_{b\geq a}\liminf_{D\to\infty}
 \frac{1}{D}\left(
       \sup_{1/(2D)\leq t\leq1/D}t^{-D+\sigma}E_D(b,t)
              \right)^{1/D}=0\; .
 \tag{20}
$$
The [proof](OPE_RG_ERROR_BUDGET.md#4-a-uniform-obstruction-when-the-output-point-moves-outwards) uses one finite-energy test vector at all margins in a common infinite-volume state. In particular a factorial loss with an additional factor $b^{-D}$ can be admissible. The [sum over distances](OPE_RG_ERROR_BUDGET.md#5-which-factorial-loss-is-admissible) shows exactly where such a factor could arise and why the existing fixed-order estimates do not yet give (20).

## 15. What one field detects at fixed separation

A different question from equality of the infinite series is whether any **finite** linear combination of separated polynomial products can be invisible to every single-field coefficient. The [finite-family argument](OPE_UV_FINITE_FAMILIES.md) uses independence of the elementary Maxwell waves at distinct points and on disjoint contours. It extends (14) to the whole span of a fixed finite tensor system, with one centred character per contour. For pure point fields it gives full column rank of a finite set of single-field tests along a dilation ray outside a discrete set, for each fixed input system. This part needs only the fixed-window scaling calculation and P's analyticity.

### Simultaneous tests at all distinct positions

There is a stronger proposed argument using the longer-period comparison and output-independent scale-index loss of [the margin proof](OPE_MARGIN_TRANSFER.md). Given independent labels $A_1,\ldots,A_I$ and a tuple $w_i$ of single-field vectors through a fixed weight at $be_0$, a [single polynomial probe](OPE_POLYNOMIAL_PROBES.md) can prescribe all the products with the $A_i$ simultaneously. For each fixed $P>0$ the probe can be chosen through a finite weight independent of $q$ so that with $r=L^{-q}$,
$$
 \left\|\left([A_i(be_0)C_q((b+r)e_0)]-w_i\right)_{i=1}^I\right\|
          \leq C r^P\|(w_i)_i\|\; .
 \tag{21}
$$
The probe coefficients can depend on the target and the scale. With the identity among the $A_i$, the probe is bounded in a fixed physical coefficient norm. For two fixed positions this gives [exactly dual probes](OPE_POLYNOMIAL_PROBES.md#an-explicit-finite-dual-for-two-fixed-point-positions) at a third point approaching the first. The input polynomials $A_i$ are held fixed. In the Maxwell calculation one prescribes two independent data on a probe leg, namely its contraction with a jet at zero and its value on a regular polynomial solution at the displaced point. Their independence follows from the singularity of the contracted field and the polynomial growth of the regular field. The [matrix transport](OPE_POLYNOMIAL_PROBES.md#5-transport-of-the-projected-matrix) uses the faster decay of the higher weight quotient to preserve rank up to the fixed margin.

By [analytic continuation and interval composition](OPE_FINITE_SEPARATION.md#2-detection-of-a-polynomial-product-by-one-insertion), (21) implies that for distinct points $x_1,\ldots,x_m$ and a tensor $X$ of independent polynomial families at those points, vanishing of $S_*(C(y)X)$ for every polynomial $C$ at one further fixed point $y$ implies that the coefficient tensor of $X$ is zero. For strictly time-ordered products the projection onto the closed single-field space also retains [the exact exponential spectral threshold](OPE_FINITE_SEPARATION.md#4-the-exact-exponential-spectral-threshold) of the earliest nonconstant slot. The interval argument permits [later Wilson spectators](OPE_FINITE_SEPARATION.md#3-wilson-spectators) and requires no variation of a contour.

### What remains for completeness

Fix two distinct positive-time points. Write $W_m$ for products through weight $m$ in each slot, including their linear span and the identity. Take $P_m$ at the first point. For $D>m$ let $\beta(m,D)$ denote the least fraction of squared norm recovered by $P_D-P_m$ on $W_m\cap\ker P_m$, with value one on an empty test space. The [successive recovery criterion](OPE_FINITE_SEPARATION.md#6-successive-recoveries-can-be-small) says exact saturation for all polynomial products is equivalent to the existence of increasing finite cutoffs $m_j$ with
$$
 \sum_{j\geq0}\beta(m_j,m_{j+1})=\infty\; .
 \tag{22}
$$
Only finite Gram matrices are needed at each step. This equivalence uses the density of the products at the two prescribed points and is independent of (21). Finite detection gives a positive recovery for some enlargement of each finite cutoff. It leaves the sum in (22) undetermined. The [four-species example](OPE_FINITE_VISIBILITY_EXAMPLE.md) has finite detection and an exponentially deteriorating least visible proportion at the same time. It is a restricted generalised free field model.

On the original finite lattice the [two-boundary construction](OPE_MIRROR_QUOTIENT.md) gives a positive identity for the physical error. Keeping both boundary layers as part of the state, the squared residual decreases by a conditional variance plus the gain from fitting the coefficients again. The final state retains only the boundary links. For the unadjusted trajectory this gives an exact alternative to the signed decomposition of Section 14. Bulk estimates for a regular mark do not automatically control the conditional transfers with the boundary retained.

## 16. Conditioning when the first point approaches the mirror

For two points at $u e_0,(u+2b)e_0$ put $2u=r=L^{-q}$ and keep $b>0$ fixed. Use the finite per-slot spaces through weights $a,d$, and project onto the single fields at $ue_0$ through a fixed weight $D$. This is a test of the same pair shape at **different reflection margins**. Its behaviour differs from (14), where all separations shrink together.

The [boundary Gram calculation](OPE_EDGE_GRAM.md) gives the following proposed estimate. Write $I=\dim\mathscr P_a$, $s_w=\dim\mathscr P_w$ and $s_{-1}=0$. For fixed sufficiently large $D$, the eigenvalues of the projected Gram form relative to the full product Gram form, in decreasing order, satisfy
$$
 \lambda_j(q)=r^{2w+o(1)}
                    \qquad (I s_{w-1}<j\leq I s_w,\ w\leq d)\; .
 \tag{23}
$$
The first $I$ values are one. The upper estimate uses the gluing of two interval operators. Their near insertions meet across the mirror and the leading scalar is their actual Gram matrix. The lower estimate on the small eigenvalues uses the [simultaneous probes](OPE_POLYNOMIAL_PROBES.md). For a fixed later spectator with zero mean, including a centred Wilson list with nonzero vector, the fraction seen at **every fixed output weight** tends to zero. This is an obstruction to stability uniform in that geometry. It does not settle (22) for one fixed geometry.

## 17. Leading coefficients in the fixed physical calibration

For fixed weight $w$, let $R_{q,w}$ be the block of exact weight $w$ of the running basis in the fixed reference fields. Let $\mathcal F_w(X)$ be the invariant polynomial obtained by pairing distinct input slots in the Maxwell limit, substituting a common regular polynomial Maxwell solution in the remaining legs, and keeping weight $w$ at the expansion centre. In the scaling input convention of [the fixed-witness calculation](OPE_FIXED_WITNESS_LIMIT.md#1-which-coefficients-have-a-limit), the proposed conclusion for (6) is
$$
 \boxed{\displaystyle
 R_{q,w}^{-1} C_X^w(r)=\mathcal F_w(X)+o(1)\; .}
 \tag{24}
$$
For a centred Wilson loop insertion the formula uses the original circulation of each homogeneous potential, as in [equation (8) there](OPE_FIXED_WITNESS_LIMIT.md#5-two-explicit-expansions). The proof matches a finite-dimensional polynomial at an intermediate separation and transports the error backwards in the lower coordinates before inverting. It uses the growing-period comparison and the fixed-order fusion estimate. The transfer to the reference torus uses the same matched combination on the different observation periods. The $o(1)$ is measured **after** the inverse in (24). It cannot be moved through an ill-conditioned matrix without a bound.

The [comparison of consecutive bases](OPE_RUNNING_BASIS.md) gives, from just the pure point Gram limits at fixed ratios, regular variation of the reflected two-point function of a fixed physical label of highest weight $a$,
$$
 \lim_{t\downarrow0}\frac{g_F(\lambda t)}{g_F(t)}
                         =\lambda^{-2a}\qquad(\lambda>0)\; .
 \tag{25}
$$
The slowly varying multiplier remains undetermined. The same note derives the corresponding energy law and checks the factor $\nu q$ in (24) against the separate weight-four area measurement.

## 18. A test on prescribed signed products at short gaps

There is a separate reduction which needs no estimate for a shrinking marked cluster. Use a fixed pair of basis labels at times $a,a+t$ and put $v_a(t)=[A(ae_0)B((a+t)e_0)]$, $f_a(t)=(1-P)v_a(t)$. In [the intermediate energy representation](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation) insert $\cos(s\sqrt H)$ **between** the two fields in the sense of a smooth test in $s$, and project off the closed single-field space. The resulting even vector distribution $W_a$ has distance $S$ from zero to its support, independent of the positive margin $a$. Use $S=\infty$ for the zero distribution. The [support formula](OPE_GAP_SUPPORT.md#2-a-support-formula-using-only-reciprocal-integer-gaps) is
$$
 \limsup_{n\to\infty}\|f_a(1/n)\|^{1/n}
     =\limsup_{t\downarrow0}\|f_a(t)\|^t=e^{-S^2/4}\; .
 \tag{26}
$$
In particular, when $W_a$ is nonzero there is a smooth compactly supported even test $\varphi$ detecting it. The same test specifies a sequence of actual polynomial products at the single gap $1/n$. In [equation (12) of the gap note](OPE_GAP_SUPPORT.md#5-one-gap-and-derivatives-of-one-input-field) only the second label is changed, by a known finite combination of its time derivatives through an order linear in $n$. The resulting states have bounded norm. Their squared best single-field error at any output cutoffs tending to infinity tends to $\|W_a(\varphi)\|^2$. Equivalently one can use [signed sums with unchanged labels](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions) at $O_\varphi(n)$ gaps between $2/n$ and $3/n$.

Thus it would suffice to prove vanishing error for these particular bounded sequences for every basis pair and test. The [heat-step reconstruction](OPE_SHORT_GAPS.md) gives a different signed sum reproducing the full vector at a fixed gap to any prescribed inverse power of $n$. It also quantifies the cost of expanding a bounded heat polynomial into ordinary translations. The fixed-order RG estimates for isolated gaps do not control these cancellations.

The [derivative orientation calculation](OPE_DERIVATIVE_ORIENTATION.md) explains a loss in applying the marked estimates to this test. For a nonnegative even $\varphi$ of support radius $R$, let $U_n$ denote the symmetric interval operator for the differentiated second label, with margins $1/(2n)$. For a nonconstant label, under the fixed-window comparison used in (25), $\log\|U_n^*\Omega\|/n\to R^2/2$. Even optimal subtraction of any fixed weight in the symmetric interval norm leaves this exponential rate. In the orientation of the original product with strictly positive **exterior** margins there is instead an operator norm limit, with error $O(1/n)$. The reversed estimate alone cannot decide the four-point deficit.

**Direct RG calculation for the signed sums.** The [period lemma](OPE_SIGNED_PERIODS.md) allows the periodic quotient to grow slowly while the gap tends to zero. For each fixed trial subtraction use at most two actual incoming labels on either side of the mirror, summing the displaced alternatives after joining each pair. Choose the joining mesh comparable to $1/(B_0 n)$ with sufficiently large fixed $B_0$. For the resulting two source variables, write $H_i^-,H_i^+$ for the single logarithmic coefficients and $J_i$ for the joint one at step $i$ after the join. The [raw integration estimates](OPE_RG_SIGNED_PAIR.md#2-the-actual-one-step-estimates-used) give
$$
 H_{i+1}^\pm=\mathcal T_i H_i^\pm\;,\qquad
 J_{i+1}=\mathcal T_i J_i+\mathcal B_i(H_i^-,H_i^+)\; .
$$
The [propagated contribution of $J_0$](OPE_RG_SIGNED_PAIR.md#4-following-the-joint-logarithm-down-to-the-last-integral) is exponentially small in $n$ after the final integration. Within each half the full coefficient $F_{AB}+F_A F_B$ must be kept. New connections created at step $i$ have a factor $g_i^2$ and an exponential in the distance across the mirror in output cells. The [remaining Gram formula](OPE_RG_SIGNED_PAIR.md#5-the-remaining-estimate-on-the-interacting-trajectory) includes every such term. Bounding the signed rows by the sum of the absolute coefficients loses the estimate on the coarser grids. This calculation concerns the test with displaced pairs, independently of the growing derivative test.

**Inside the integration.** The [one-step calculation](OPE_RG_DISPLACEMENT.md) isolates the declared regions using P's displacement cutoff, and integrates the free terms of odd displacement degree before taking their absolute bounds. For a fixed scalar history it gives $\mathcal T_i=\mathcal D_i+g_i^2\mathcal L_i+O_M(g_i^4)$ in a grouping of the raw records. Here $\mathcal D_i$ is deterministic substitution. [The correction](OPE_RG_DISPLACEMENT.md#5-the-leading-operators-and-their-signs) includes the cubic derivative of the classical action. [The weight-four calculation](OPE_RG_QUADRATIC_FLOW.md) follows the estimate through the changes of representatives and the prepared cover iteration.

On the [limiting Gaussian equation quotient](OPE_RG_SIGNED_GAUSSIAN.md) one can also sum the signed displacements with their internal contractions before taking norms. At mesh $s\geq b/n$ for fixed $b>0$, the tail above weight $D$ is bounded by $C_b 2^{-D}s^{-p}e^{C/\sqrt s}$ for $s\leq1$. The distance gain in the new mixed rows absorbs this dependence on $s$. The unresolved step is the corresponding cancellation for the actual nonlinear substitution and its integrated corrections. An improvement in $g_i$ alone leaves the absolute coefficient cost at that substitution.

## 19. A convergent expansion with additional local fields

Here work in a common periodic infinite-volume reflection representation. This result uses the interval estimates and analyticity of I and P independently of the proposed marked cluster estimates. The outputs retain the input labels in an ordered composite. They use infinitely many relative time derivatives, defined by the [energy filter](OPE_ENERGY_FILTER.md) and a [limit of separately smeared fields](OPE_FILTERED_LOCALITY.md#3-approximation-with-small-support-in-every-time-variable).

For any finite list of ordinary polynomial labels at distinct positions in a fixed interval of width $\ell$, choose any output position $(a,\mathbf y)$ strictly inside. There are finite sums of these common-time forms $Y_n$ at $\mathbf y$ for which the interval operator satisfies
$$
 \|X_\ell-T(a)Y_n T(\ell-a)\|\leq C e^{-c n^{1/32}}\; .
 \tag{27}
$$
The [proof and coefficients](OPE_FILTERED_SPATIAL.md) include distinct points at equal time. After real time smearing, each output is affiliated to the original polynomial graph algebra of any open region containing the smeared point. For [spatial Wilson lists and mixed products](OPE_FILTERED_WILSON.md) on strictly ordered planes, (27) holds with output contours translated to a common centre. Their assigned radii are retained. Equal-time Wilson lists can be grouped by plane. The alternative construction keeping individual contour radii at tied times gives convergence without the stated degree estimate. General Wilson contours inside bounded intervals admit [an expansion of the vacant gaps](OPE_FILTERED_PRODUCTS.md#4-transport-of-the-scalar-approximation) which keeps those intervals.

The [ordered product argument](OPE_FILTERED_PRODUCTS.md) takes the energy difference $E_i-E_m$ between the $i$th intermediate state and the final incoming state. Each exponential $e^{-t_i(E_i-E_m)}$ is approximated by an entire filter times a polynomial. The incoming margin pays for negative differences. The [explicit version](OPE_FILTERED_RATE.md) uses polynomial factors of degree at most $n+\lfloor n^{1/16}\rfloor$ multiplying prescribed rescalings of the filter. For fixed positive gaps without moving the spatial arguments the exponent in (27) improves to $1/16$. The successive differences in (27) are absolutely summable in operator norm. The estimate is for grouped terms, and $n$ does not measure the engineering weight of a field of P.

For the **ordinary** single-field problem there is a [criterion with one fixed filter](OPE_FILTERED_PRODUCTS.md#6-relation-to-the-original-completeness-problem). Keep the unscaled $h$ of the filter note and one time and spatial point. Then
$$
 \mathcal V=\mathcal H_{\rm poly}
 \quad\Longleftrightarrow\quad
 (1-P)T(a)D_h(A,B)\Omega=0
        \quad\text{for every pair of basis labels }A,B\; .
 \tag{28}
$$
Powers of the argument of $h$ can be absorbed into the physical derivatives of $B$. Affiliation of the smeared composites to the original local algebra does not establish the right hand side of (28). In particular (27) gives no proof that the deficit in (12) vanishes for ordinary fields, or that fixed Wilson loops can be replaced by single ordinary fields.

The [universal sequence of ordinary polynomial marks](OPE_UNIVERSAL_MARK.md) turns (28) into a test directly on the physical Gram minimisation. At gap $1/n$ use the same polynomial $q_n$ of the energy difference for all pairs, realised by $B^{(n)}=q_n(-\partial_0^{\rm phys})B$. Given any derivative budget $M_n$ with $M_n/n\to\infty$, even arbitrarily slowly, the sequence can be chosen within that budget eventually. With $P_n(a)$ the ordinary projection through weight $n$ at $ae_0$, (28) is equivalent to
$$
 \lim_{n\to\infty}
   \|(1-P_n(a))[A(ae_0)B^{(n)}((a+1/n)e_0)]\|=0
                       \quad\text{for all basis pairs}\; .
 \tag{29}
$$
The product vectors converge in norm before projection. A fixed linear derivative budget cannot approximate this specific scalar filter uniformly under the indicated heat weight. [The calculation on the actual reflected mark](OPE_UNIVERSAL_MARK.md#5-size-of-the-actual-mark-with-symmetric-margins) separately gives its symmetric interval growth under the fixed-window comparison. The missing estimate is on the signed error in (29).

## 20. The physical norm of the signed mark and ordinary local trials

Three estimates now separate the part that can be proved inside the interacting iteration from the outstanding completeness assertion.

**Propagation at fixed weight.** The [calculation in changing fluctuation units](OPE_RG_CHANGING_UNITS.md) follows the isolated cover row after the switch, at every fixed weight $D$ and a common root. For incoming and outgoing units $g,g'$ and the Taylor cutoff $N=N(D)$, let $Z_g F$ have coefficients $g^r a_r$ through degree $N$. The actual step and the conditional Gaussian step with leading equation controls obey
$$
 \|Z_{g'}T_i F-\mathcal A Z_g F\|
          \leq C_{M,D,N}g\big(\|Z_gF\|+g^N\|F\|_{\rm lev}\big)\; .
 \tag{30}
$$
The physical Wick reading and the remaining ordinary Taylor coefficients can be iterated without decreasing the spatial exponent at successive steps. Over $k$ controlled ordinary steps the physical inverse costs at most $M^{Dk}\exp(C_{M,D,N}\sum_i g_i)$. No uniformity in $D$ is inferred.

**Exterior observations.** There is a separate way to retain the signs in the actual interacting calculation. Use the [seminorm on the extracted row](OPE_RG_EXTERIOR_TEST.md#2-the-exterior-test-at-a-retained-grid) given by testing against all reflected observations of the retained links of unit reflection norm whose backward dependence stays in their half. For the signed sums at gaps $2/n$ to $3/n$ this norm is bounded independently of $n$. It recovers the entire physical Gram error in the successive limits, even for an arbitrarily slowly increasing retained index $j(n)$ no finer than the join. The [single-probe proof](OPE_RG_EXTERIOR_TEST.md#3-recovery-by-a-single-retained-probe) controls the aggregate effect of the generated mixed rows. The test used to recover the norm can itself contain two separated polynomials. Recovery does not establish approximation by one ordinary field.

**Which local trials are exhausted by the ordinary fields.** Write $s_j=L^{-j}$. On a fixed patch in grid units consider any gauge invariant Borel function $F$ with $\mathbb E|F|\leq C s_j^{-p}$ for fixed $p$. For each $\sigma>0$ there exists a fixed finite weight $D$ such that at each fixed sufficiently large period
$$
 \operatorname{dist}_{*,K,T}(\widehat F,\mathcal V_{D,K,T})
                                \leq C_{T,\sigma,p}s_j^\sigma\; .
 \tag{31}
$$
For original links $j=K$ and $\widehat F=F$. For the retained grid use the conditional pullback to the original links and take late cutoffs at each fixed $j$. The [proof](OPE_RG_FIXED_PATCH.md) uses the conditional Haar density, a polynomial projection of degree $O(j)$ and a single analytic mark with a power bound. It also covers [shrinking Wilson loop ensembles](OPE_RG_FIXED_PATCH.md#7-a-growing-number-of-microscopic-wilson-links) of total microscopic length and connected support $O(K)$ with W's divisions in their permitted range.

The [conditional witness theorem](OPE_RG_CONDITIONAL_WITNESS.md#2-conditional-invisibility-to-all-powers) combines these facts. A nonzero component missed by ordinary single fields is equivalent to a sequence of unit-bounded exterior tests detecting the signed pair while their conditional means given any fixed box of retained links at the centre are $o(s_j^p)$ in essential supremum for every fixed $p$. This uses the specified diagonal of physical limits. No argument here excludes such a sequence. The conditional response on two boxes at fixed physical separation is not determined by their separate conditional means.

The two outer choices in the patch criterion matter. [A finite-power obstruction](OPE_RG_FIXED_POWER_LIMIT.md) follows from the translation spectrum and P's Euclidean covariance. If a finite single label at $a e_0$ equals $T(a)\xi$ with $\xi\in\operatorname{Dom}H^{1/2}$, then $H\xi=0$. A translated single field with a positive-energy component therefore cannot lie in any one finite filtration at the output point. Its expansion over all weights is exact. The same obstruction to one common fixed radius and power holds for a nonconstant pair by spatial reflection. It gives no obstruction when those parameters can be chosen separately for each tolerance.

## 21. How the patch diameter affects convergence

Take the retained mesh $s_j=L^{-j}$, a native expansion point strictly inside the half and fixed positive exterior margins. The two distances $s_j^\alpha$ and $1/j$ give different approximation problems.

**Several separated patches.** The [extension to disconnected sets of links](OPE_RG_SEPARATED_PATCHES.md) proves (31) uniformly over positions of any fixed number of links within radius $A s_j^\alpha$ of the expansion point for fixed $0<\alpha\leq1$. One may use an arbitrary joint function under the same mean bound. It is essential to carry the components separately through the early steps. Connecting them at the initial mesh would charge a path of order $s_j^{\alpha-1}$. The [period estimate](OPE_RG_UNIFORM_PATCHES.md) uses a fixed reflected array to make the constants uniform in large periods.

**Inverse logarithmic distances.** Let $\Pi_m$ project onto the closed span of lists of at most $m$ ordinary fields. Consider sums of alternatives, each reading at most $m$ fixed-size patches, with the sum of their mean absolute sizes at most $s_j^{-p}$. Optimise the fixed radius and $p$ outside the physical limits, as in [the two approximation problems](OPE_RG_PATCH_SPACES.md#1-the-two-approximation-problems). Inside a ball of radius $O(s_j^\alpha)$ the limiting distance from $[X]$ equals $\|(1-\Pi_1)[X]\|$. For the prescribed time-axis positions at successive gaps of order $1/j$ the limiting distance equals $\|(1-\Pi_m)[X]\|$. In particular the latter error is zero for any separated polynomial list of length at most $m$. The [retained matching estimate](OPE_RG_RETAINED_ACCURACY.md) pays the signed coefficient cost by choosing a sufficiently high but fixed accuracy for each slot. It preserves the original exponent of the individual field up to an arbitrarily small fixed loss. The [Fourier lower bound](OPE_RG_GAP_COST.md) explains a limitation of further compression by the same scalar method.

**A quantitative case with ordinary single outputs.** For the time-axis geometry at $1/j$, take any fixed number of local invariant polynomial factors per alternative, with each factor bounded by one on the indicated complex charts. For signed coefficients of total absolute size at most $L^{pj}$ with $0\leq p\leq8$, choose $c_*>\max(0,p-4)\log L$ and put $d(j)=\lceil c_* j/\log j\rceil$. For every fixed $N>0$ the [estimate through power eight](OPE_RG_POWER_EIGHT.md) gives, uniformly in these sums,
$$
 \limsup_{T\to\infty}\limsup_{K\to\infty}
      \operatorname{dist}_{*,K,T}
       \big([\widehat X_{j,K}],\mathcal V_{d(j),K,T}(x)\big)
                                     \leq C_N j^{-N}\; .
 \tag{32}
$$
For $p<8$ the error is exponentially small in $j$. At $p=8$ the proof uses the quadratic displacement estimate and the [linear strength calculation](OPE_RG_STRAIGHT_STRENGTH.md). The latter identifies the straight determinant increment as $-m_0\nu$ at block ratio $L^{m_0}$, with $\nu=2c\log L$ in W's normalisation. This limits the accumulated cost in the scaled quadratic row to a power of the grid index. The analytic bound in (32) is stronger than the mean bound in (31). The unrestricted signed construction is not known to satisfy this particular budget.

**The unresolved rate.** A nonzero deficit would give exterior tests with a response to two patches at distance comparable to $1/j$ even though, on an appropriate diagonal, the conditional response at either moving patch separately is smaller than every mesh power. The [moving-centre calculation](OPE_RG_LOG_DISTANCE.md#3-suppressing-the-response-on-each-moving-patch-separately) retains the joint dependence. There is also an [exact rate for two analytic probes](OPE_RG_PROBE_RATE.md#6-keeping-the-individual-output-weights). At index $j$ asymptotic to $\eta n$ take the prescribed finite grid in $[1/n,2/n]$, the worst ordinary projection error for two chart-normalised probes, then its upper $n$th root and the supremum over fixed radii. With $S_{AB}$ as in Section 18 for each basis pair, the result is
$$
     B(\eta)=\sup_{A,B} L^{-\eta(d_A+d_B)}\exp(-S_{AB}^2/8)\; .
 \tag{33}
$$
Ordinary completeness is equivalent to $B(\eta)=0$ at **one fixed** $\eta>0$. A bound tending to zero merely as $\eta$ tends to infinity cannot prove this. In particular the first possible nonconstant pair weight gives $B(\eta)\leq L^{-8\eta}$ whether or not completeness holds.

## 22. Real patch data, signed sums and several gaps

We can now separate the size of an observation on the **real** retained field from the size of its analytic continuation. We can also allow a fixed number of alternative positions to coalesce, and determine the rate at which general signed tests would see a missing component. These results have different hypotheses.

**Real patch functions.** A [short-distance reading of the fitted column](OPE_RG_SHORT_READING.md) uses P's scaled two-point system and bounded retained probes on the opposite side of a nearby mirror. For a patch function of mean absolute size at most one, this gives a coefficient bound $C L^{-((1-\delta)d_A-\varepsilon)j}$ at each positive weight $d_A$ of a fixed high-order fit. The losses are fixed before choosing the fitting order. For a fixed number of disjoint patches at inverse-polynomial separations as specified in [the joint density calculation](OPE_RG_REAL_PATCHES.md), write $\mu$ for the retained marginal on their union and $\pi$ for the product of their separate marginals. For every $\zeta>0$ the estimate in physical upper limits is
$$
                 \left\|\frac{d\mu}{d\pi}-1\right\|_\infty
                                   \leq C_\zeta L^{-(8-\zeta)j}\; .
 \tag{34}
$$
For sufficiently large fixed radii a pair of weight-four probes gives the matching logarithmic exponent already in $L^1(\pi)$. The [sharpness proof](OPE_RG_REAL_PATCHES.md#7-sharpness-of-the-exponent-of-the-unsigned-density-ratio) uses a vacuum contraction, so it gives no positive lower bound on the single-field deficit.

**Whole signed sums.** In the inverse logarithmic geometry of Section 21 take finite sums with at most $m$ patches per summand. The union of available positions may increase on the prescribed comparison grid. For $p<8$ it suffices to require
$$
                              \mathbb E|X_{j,K}|\leq L^{p j}
 \tag{35}
$$
on the complete sum. [The conditional decomposition](OPE_RG_SIGNED_MEAN.md#1-an-estimate-for-overlapping-alternatives) uses (34) only for at most $2m$ patches at a time. It gives (32) with exponentially small error under (35), with arbitrary measurable functions on each permitted set. The earlier proof at $p=8$ still requires the analytic product bound. [For the actual Chebyshev trial](OPE_RG_SIGNED_MEAN.md#5-the-coefficient-loss-is-realised-in-the-chebyshev-observation) of two nonconstant fields, the exponential coefficient cost survives even in the mean absolute value of the final sum.

**Fixed numbers of placements.** Suppose the total number of available positions is fixed and every summand has all its internal distances bounded below by $c/j$ in a window of length $C/j$. Positions in different summands may approach one another much faster. The [divided-difference calculation](OPE_RG_MERGING_ALTERNATIVES.md) gives, conditional on the earlier ultraviolet and margin estimates, for each $N$ and any fixed finite $p$ in (35), a fixed ordinary weight $D_N$ with
$$
 \operatorname{dist}_*\big([\widehat X_{j,K}],\mathcal V_{D_N}(x)\big)
          \leq C_N j^{-N}\|[\widehat X_{j,K}]\|_*+C_N L^{-j}
 \tag{36}
$$
in the specified successive physical limits. This gives convergence for uniformly bounded reflected inputs in this class even above power eight. Uniformity in the number of placements would be an additional assertion.

**Several gaps.** Equation (33) holds also for arbitrary joint functions with the mean bound one, by [the real two-probe comparison](OPE_RG_REAL_PATCHES.md#6-polynomially-small-gaps-and-the-exact-two-probe-rate). For gaps $y_i/n$ in a fixed positive shape box $Y$ and $j=\eta n+O(1)$ let $B_{m,p}(\eta)$ be the worst upper $n$th root of the error for sums satisfying (35), with the ordinary weight limit first at each $n$ as specified in [the several-gap note](OPE_RG_MULTIGAP_RATE.md#3-the-retained-measurement). Its support parameter $S_{\mathbf A,Y}$ uses the cosine of the square root of the weighted sum of intermediate energies. With $w(\mathbf A)$ the total input weight,
$$
           B_{m,p}(\eta)=
              \sup_{\mathbf A} L^{\eta(p-w(\mathbf A))}
                                      e^{-S_{\mathbf A,Y}^2/4}\; .
 \tag{37}
$$
Here the supremum after taking the rate is over fixed ordinary tuples, with identities permitted. The result determines the critical cost in terms of support distances whose values in Yang–Mills are still unknown.

**Number and cost of short gaps.** For one pair use times $t_i\in[\alpha/j,\beta/j]$ with $0<\alpha<\beta$. Suppose the scalar multiplier $\sum_i c_{j,i} e^{-t_i E}$ has subexponential $L^2(dE)$ norm, the signed vectors are bounded and their ordinary complement does not tend to zero. The infima over such sequences of the upper placement density and the upper coefficient rate, respectively, are
$$
    \frac{S_{AB}^2}{8\beta}\;,\qquad
    \frac{S_{AB}^2}{4\beta}\mathsf K(\alpha/\beta)\;,\qquad
    \mathsf K(k)=\int_0^{\pi/2}
                \frac{d\theta}{\sqrt{1-k^2\sin^2\theta}}\; .
 \tag{38}
$$
The [placement calculation](OPE_RG_NUMBER_OF_GAPS.md) uses the orthogonal projection onto the scalar exponentials. The [coefficient optimisation](OPE_RG_OPTIMAL_COST.md) uses a different placement of the nodes to control the cost of inverting that projection. Without the scalar norm condition we obtain the improved upper bound on coefficient cost, with the original lower bound from (26). This is still a conditional description of detection. Proving that every $S_{AB}$ is infinite remains necessary for ordinary completeness.

**Dyson–Schwinger test.** [The conditional equation](OPE_DYSON_SCHWINGER.md#2-a-mixed-conditional-equation-on-the-actual-retained-field) expresses a mixed derivative of the joint response as a conditional third cumulant of the exterior observation and the two chord scores. A missing component forces a signal in this cumulant at the selected placements by equation (3) there. The equation does not bound its size. [The distinction between asymptoticity and completeness](OPE_DYSON_SCHWINGER.md#4-interpretation) matters in comparing with the usual OPE literature.

## 23. Proof status

For (14) the [extraction lemma](OPE_UV_EXTRACTION.md#1-the-estimate-at-a-fixed-terminal-field) keeps the unused singleton coefficients summed before taking their norms. The [moving-word estimate](OPE_UV_MOVING_POINTS.md#the-scaled-word-estimate) now carries the discrepancy from the start of the auxiliary window. For (15)–(16) the new points requiring scrutiny are the comparison with a polynomially increasing terminal side in [Section 2 of the margin argument](OPE_MARGIN_TRANSFER.md#2-comparing-with-the-last-gaussian-on-a-longer-time-interval) and the output-independent scale-index loss in its Section 5. The estimates in the notes are proposed proofs, with the stated inputs from P and the four main manuscripts.
