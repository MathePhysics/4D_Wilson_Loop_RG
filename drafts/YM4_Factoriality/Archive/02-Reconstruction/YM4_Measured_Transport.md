# From orthogonal comparisons to the adjoint transport

Use the true unselected Wilson history, the scalar hypotheses and the measured inputs of [the frame construction](YM4_Measured_Frames.md). Set $d=\dim \mathfrak g$, $G_0=\operatorname{Ad}G\subset O(d)$, $\mathfrak h=\operatorname{ad}\mathfrak g\subset\mathfrak{so}(d)$. Work at a fine index $j$, including fixed multiples of $\log j$ successive coarsenings. All indices are still comparable with $j$. In particular $X\ge j/P_j$ where $P_j$ denotes fixed powers of $1+\log j$. A claim outside negligible probability below means probability $O_q(j^{-q})$ for every fixed $q$ on a prescribed polynomial patch, before taking the microscopic limit. The final number of observations per output in these arguments is polynomial in $j$ with fixed, possibly large, powers.

## Differences under averaging in four directions

We record the relevant consequence of [the local sum estimate (1)](../04-Wilson-RG/YM4_RG_Local_Sums.md). Let $B$ be a mesh ratio comparable to a sufficiently small fixed power of $j$. For a local skew matrix $E_x$ conjugated at its own root by $G_0$, $\|E_x\|\le C$ and $\|E_x\|_p\le h$, use a common tree to transport to a single frame. Write $\bar E_x$ for this transported matrix. For scalar weights supported in an $O(B)$ box,
$$
     \left\|\sum_x w_x\bar E_x\right\|_p
       \le C_p\big(B^{1/2+3/40}\|w\|_2+
                    B^{C_0}P_j j^{-1/8}\|w\|_1\big) h
                       +C_{p,q}j^{-q}\|w\|_1.                    \tag{1}
$$
Use the estimate on the spatial sections separately, summing the second norms of the weights by Cauchy–Schwarz over time. For a box with logarithmic extra factors in the side allow $P_j$ on the first term as well. A common path from the root of a section to the desired point changes no norm; the differences between other routes cost the second term by the plaquette filling as in the cited proof. The proof works for this matrix representation because its invariant skew space is zero. Indeed a commuting matrix on the complexification of the adjoint representation is scalar by simplicity, and a scalar skew matrix vanishes. The same applies separately to $\mathfrak h$ and $\mathfrak h^\perp$. This is the only change in the centring by gauge invariance in the local sum proof.

The inputs here are local functions of the true finer histories, microscopic measurements and private random choices, as in that proof. Support in a logarithmic power of the current spacing is also allowed. In the proof use the same separated boxes of radius $B^{1/1500}$, which eventually contain that support and all the fixed enlargements and polynomially many logarithmic collars used in localising the histories. The packing, coupling and integration estimates are unchanged. For comparisons requiring a local computation of the next levels one uses the localised rules at logarithmic-square radius, at negligible one-site cost. The true histories themselves are retained.

Use the orthogonal averaging rule of [the spatial reconstruction (2)](../06-Spatial-reconstruction/YM4_Spatial_Global.md#a-stable-averaging-rule-on-a-spatial-block) in four dimensions, with a face mean over $B^3$ edges and a volume mean over $B^4$ sites. Use the first $d$ eigenvectors of its block connection Laplacian, scaled to be orthonormal for the mean. On the regular branches use the orthogonal polar part. It suffices here to set arbitrary orthogonal outputs on the other branches. For estimates in true frames orient the basis by making the mean after transport to the block centre positive symmetric. These are comparison-only choices. The rule on the measured data can use any fixed measurable orthonormal basis.

In small common frames the derivative in the incoming skew directions, with the true comparison transports fixed at identity, is
$$
       T_B E(c)=B^{-4}\sum_{x\in Q(c_-)}
                 \sum_{k=0}^{B-1} E_{x+k\hat\mu,\mu} .             \tag{2}
$$
Indeed the constant columns at the flat input have gap $c/B^2$. Differentiating gives the internal divergence equation for the adjusted edges and zero mean for the site correction. Sum that equation over each slice up to a given coordinate level. The mean of the adjusted normal differences on internal faces is zero. The endpoint correction on an exterior face is consequently the sum of the internal plane means with the linear multiplicities given by the zero block mean. This is (2), the same computation as in three dimensions. Equivalently take the site adjustment in the mean of the straight paths. All internal adjusted terms sum to zero and every exterior edge has the same multiplicity. If using nonzero comparison connectors, expand about their identity together with the incoming edges. Their derivative is a site difference of the mean infinitesimal connectors. It is in $\mathfrak h$ for true connectors.

The first two derivative bounds on the small branches are $C B^C$ on a ball of radius $c B^{-C}$ in maximum norm by the spectral projection on the circle of radius $c/B^2$, followed by mean polar adjustment. Indeed the resolvent has norm $C B^2$ there and the matrix sizes, coordinate evaluations and normalisations are polynomial; the mean and face matrices stay on the smooth polar branch after decreasing the radius. The constants of these fixed derivative bounds do not depend on the moment order. In the Taylor comparison of two inputs the error is at most
$$
              C B^C\epsilon \max_e\|E_e\|                       \tag{3}
$$
if both inputs and the common comparison connectors are within $\epsilon$ of identity and $E_e$ are skew parts of their left differences. This follows from the mean value formula in log coordinates and the cubic error of skew extraction. Weights in (2) have first norm $B$ and second norm at most $C/B$.

### A common deterministic calculation with two inputs

Start on the repaired mesh of [(3) of the frame calculation](YM4_Measured_Frames.md#making-large-errors-rare-on-a-slightly-coarser-grid). At each subsequent step let $Z^0$ be the result starting with the true adjoint links at that mesh, and $Z^1$ the result starting with the measured orthogonal links. Both use (2) with its nonlinear rule. Let $V$ be the actual straight field on the current grid, with $U=\operatorname{Ad}V$. Orient each input from the preceding comparison and each output by true coordinate-tree transports in $U$. All the following bounds refer to these hidden orientations. Fixed choices on the small branches are covariant at their root, and an independent Haar frame can be used elsewhere. To allow a common change of the measured bases, all operations on the low subspace and the polar factors are equivariant. For a local rule with overlapping computations choose the same deterministic basis at each measured block and use the true transports only in the comparison.

Write $B\asymp j^\sigma$ on successive jumps, $\sigma>0$ fixed sufficiently small after the repair exponent. On any fixed number of jumps, for each fixed even $p\ge8$ one has
$$
 \begin{split}
 \sup_e\|Z^0(e)-U(e)\|_p&\le C_p B^{C_2}P_j/\sqrt j,\\
 \sup_e\|P_{\mathfrak h^\perp}\operatorname{skew}
                    (Z^0(e)U(e)^{-1})\|_p&\le C_p B^{C_2} P_j/j,\\
 h_{\rm new}&\le B^{-1/4}h_{\rm old}+C_{p,q}j^{-q},
      \qquad h=\sup_e\|Z^1(e)-Z^0(e)\|_p .                       \tag{4}
 \end{split}
$$
The fixed power $C_2$ can be taken independent of the number of jumps. Here is the induction. On an $O(B)$ patch put the true links and connectors in a common tree gauge. The links, connectors and true next transports are within $C B^C P_j/\sqrt j$ of identity outside negligible probability by the small-plaquette bounds on each intervening grid, multiplying the fixed-step translated paths and filling their returns. Compute the first estimate by (2) on the input difference from $U$. The response of the rule applied to $U$ itself differs from the actual coarser link by at most $C B^C P_j/\sqrt j$ by the derivative bound and the same tree estimate. For (2) on a difference, (1) costs $C_p B^{-17/40}h$ plus the small first-norm term. For (3) use $\|\max_e |E_e|\|_p\le C B^{4/p}h$. Take the common good radius for the two inputs to be $j^{-\eta}$ with $\eta>0$ strictly smaller than both the initial power in (3) of the frame calculation and $1/4$. Choose $\sigma$ so that every fixed power here times $j^{-\eta}$ fits within $o(B^{-1/4})$. The first estimate now follows by summing the contractions. The identical difference argument with no true-output error gives the last line.

For the middle estimate expand the first computation about the trivial pair. The first-order true-field, true connector and true-output variations belong to $\mathfrak h$. Only the incoming perpendicular part remains in the linear term (2). The errors in second norm or $p$-norm have size at most $C_p B^C P_j/j$ by the first estimate at $2p$ and Taylor's second derivative bound. Apply (1) to the perpendicular part and sum the contractions. All inductions can use the preceding bounds at every fixed moment, first at the repaired grid and then at each of the finitely many steps. The good radius can be made strictly larger than the moment scale by a power of $j$, so bad events cost $O_q(j^{-q})$ by taking moments high enough. Locality of the comparison rotations and differences in (1) follows by geometric summation of the earlier block sizes, including the bounded initial repair range. This proves (4).

Consequently after sufficiently many **fixed** jumps the last difference costs $O_q(j^{-q})$ for any prescribed fixed $q$, by choosing the number with $\sigma q_{\rm steps}/4>q+1$ and using a sufficiently large additive-error power. In particular one may fix the length so that the two outputs differ by less than $j^{-2}$ outside negligible probability. Let $l$ be this new reached index, $W$ the measured field, and $O_x$ the comparison matrices, so $O_x W_{xy} O_y^{\mathsf t}$ is the $Z^1$ input in true coordinates.

## Locating the Lie algebra

Fix a small $\delta>0$ below the polynomial allowances for the estimates of the scaled curvature, and then take $\sigma$ above sufficiently small compared with $\delta$. Put $r\asymp j^\delta$ in units of $a_l$. For a real smooth plaquette weight $w$ obtained by sampling $r^{-2}\psi((x-x_*)/r)$ on one orientation, with $\psi$ of fixed bounded support, use
$$
       C(w)=\sum_p w_p\,\sqrt{X_l}\operatorname{Ad}_{P_{p_-}}
                                    \operatorname{Log}V_l(\partial p).
$$
Clip the log outside the small chart, as in the curvature estimate. Use the measured orthogonal field for the same formula with conjugation of skew matrices, denoting the result by $M(w)$. Use the same paths, based at $x$. They can go to polynomially many such boxes in a region of diameter $C r^2$, with length $O(r^2)$. Then for every fixed $p$,
$$
     \|\,O_x M(w)O_x^{\mathsf t}-\operatorname{ad} C(w)\,\|_p
                                      \le C_p j^{-\eta_1}         \tag{5}
$$
for some fixed $\eta_1>0$.

Indeed in the common true tree frame expand the plaquette products and transports, using the high moment bounds in (4) and polynomial path and box counts. Up to $P_j (B r)^C/\sqrt j$ in the stated norm, the difference is $\sqrt{X_l}$ times the sum of the skew edge discrepancies against $d_4^*w$. The term linear in the difference of the transporting paths multiplies a plaquette deviation, since the identity is fixed by conjugation. The difference coefficients have first norm $O(r)$ and second norm $O(r^{-1})$. Apply (1) on the local box and conjugate the result to the common root; changing tree routes costs the Taylor allowance. This gives $C_p B^{C_2}P_j r^{-17/40}$ plus a polynomial times $j^{-1/8}$. The choices give (5). This argument uses a smoothed curvature; the individual plaquette error from (4) would not give (5).

Choose $n=\lfloor r\rfloor$ disjoint translates of one such weight on a spatial line, with spacings a fixed large multiple of $r$ and time centres equal. Take $\psi$ nonnegative of positive integral. The covariance coefficient of each $C(w)$ is bounded below by a fixed positive constant using a smooth one-form with constant curl on the support and bounded curl norm on the enlargement. For the whole list use the disjoint variations on the separate boxes. The upper bound follows by the kernel between boxes and the bounded coefficient second norm on one box. Hence the [directional and quadratic moment estimates in the repair calculation](YM4_Measured_Frames.md#making-large-errors-rare-on-a-slightly-coarser-grid) apply with errors polynomial in $r$ times a fixed inverse power. In particular
$n^{-1}\sum C(w) C(w)^{\mathsf t}\ge c1$
outside negligible probability, by the same Hilbert–Schmidt estimate on the quadratic coefficient matrix of the average. Here this is a matrix on the colour space. In the measured coordinates take the leading $d$-dimensional spectral projection of
$$
                n^{-1}\sum M(w)\otimes M(w)
$$
on skew matrices, using the Hilbert–Schmidt metric. Its distance to the projection on $O_x^{\mathsf t}\mathfrak h O_x$ is at most a negative power outside negligible probability by (5) and the gap just proved, using higher fixed moments at a decreased power.

Choose a rotation $R_x\in O(d)$ bringing the measured projection as close as possible to the fixed projection on $\mathfrak h$, allowing a finer negative-power net error. Put
$$
        N_0=\{g\in O(d):g\mathfrak h g^{-1}=\mathfrak h\}.
$$
Then $O_x R_x^{\mathsf t}$ is within $Cj^{-\eta_2}$ of an element $h_x$ of $N_0$, for some fixed $\eta_2>0$, outside negligible probability. Indeed the orbit map on orthogonal matrices has differential with kernel the Lie algebra of the stabiliser at identity. On its orthogonal complement the differential is bounded below, giving the local distance estimate by Taylor's theorem on normal exponentials. Compactness gives the assertion. Use nearest projection on the fixed tubular neighbourhood to specify $h_x$ in the comparison, and invariant auxiliary frames on failure.

Conjugation by $h\in N_0$ on $\mathfrak h$ induces a Lie algebra automorphism $\beta_h$ of $\mathfrak g$. Conversely every automorphism is orthogonal in the invariant metric and induces this action. The commuting scalar ambiguity is $\{\pm1\}$ by simplicity. In particular $N_0=\{\pm u:u\in\operatorname{Aut}\mathfrak g\}$ and its identity component is $G_0$. For the last assertion one may use that every derivation of a compact simple algebra is inner. Directly, the automorphisms preserve the negative Killing metric, and for a derivation orthogonal in the skew matrices to $\mathfrak h$, the commutator with $\mathfrak h$ lies both in $\mathfrak h$ and in its orthogonal complement by trace invariance. It vanishes, so this derivation is zero. The quotient by the identity component is finite by compactness.

Project $R_x W_{xy} R_y^{\mathsf t}$ onto $N_0$. The result differs from
$h_x^{-1}\operatorname{Ad}V_l(xy)h_y$
by at most $j^{-\eta_3}$ outside negligible probability for some $\eta_3>0$. The component in $N_0/G_0$ is then exactly $[h_x]^{-1}[h_y]$. In particular relative discrete labels on any polynomial path are known at once, without accumulating angular errors along the path. For each weight in (5) one has a measured Lie vector
$$
         \widehat C(w)=\operatorname{ad}^{-1}
                P_{\mathfrak h}(R_x M(w) R_x^{\mathsf t}) .
$$
It differs from $\beta_{h_x}^{-1} C(w)$ by a fixed negative power outside negligible probability by (5) and the moment bounds. The sign in $h_x$ has no effect on this assertion. An absolute outer automorphism at one root has not yet been fixed.

## Fixing the discrete outer choice

Let $\mathcal O=\operatorname{Aut}(\mathfrak g)/G_0$. We use a fixed finite list of characters of $G_0$ in addition to the adjoint. This list can be chosen before fixing the common marked construction, as in [IV's choice of representations](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2452). Every such character is available on $G$ by pullback. We use the physical multiplier result for centre-trivial targets on these characters.

For each nonidentity element of $\mathcal O$ some character of $G_0$ changes under it. Indeed in a choice of chamber it permutes the simple roots nontrivially and hence the fundamental weights. Take a common multiple of a moved fundamental weight in the root lattice; the two dominant weights are distinct. The characters are distinct and their Taylor series at identity differ by analyticity on the connected group. In particular, for finitely many choices of $\pi$, degrees $k$ and real or imaginary parts, the real tensors
$$
        Q_\pi(v_1,\ldots,v_k)=
          \operatorname{part}\,\frac{\operatorname{Tr}
                    (d\pi(v_1)\cdots d\pi(v_k))}{\dim\pi}
$$
have trivial common stabiliser in $\mathcal O$. Their diagonal restrictions already suffice for that assertion. Keep the order in the displayed tensor.

### A separated observation of the tensor

Use units of $a_l$ and the length $r$ from (5). In a spatial plane at time zero choose $k$ small squares of side comparable to $r$, mutually separated by a large fixed multiple of $r$. Use independently translated squares, with smooth spatial averaging weights as in the proof of (9) of the quadratic calculation, now sampled in template units $1/r$. For each translation choice make one oriented polygon by choosing either route between opposite corners in each of the $k$ squares and common connecting paths. The paths can be chosen with the same room as in that construction. In particular each changed region includes the two perpendicular leads, the adjacent turns and a fixed extra common length at its ends. Give this whole part its own rigid translation. The next pieces can return to the fixed connecting paths in empty boxes. There are open lengths of order $r$ between the changed regions, and the two choices have the same directed endpoints. Take the signed difference in every choice and the part used in $Q_\pi$.

Use the averaged graph readings at starting width a fixed multiple of $a_l$ with numerical divisions to the $a_l$ grid (a fixed further subdivision can equivalently be used in the path law). Use common graph choices on unchanged portions. End data of the changed arcs can be coupled by taking the same independent parameters at the common turns, with extra turns inside the changed part where necessary. Each actual reading has its own prescribed marginal. Let $Y$ be the resulting mixed difference averaged also over the independent translations, including a factor $X_l^{k/2}$. Let $A_1,\ldots,A_k$ be the corresponding linearly averaged rooted square currents on $V_l$, expressed as scaled sums of plaquette logs in a common tree. For sufficiently small $\delta$ depending on the fixed tensors,
$$
       \mathbb E[Y\mid V_l]=Q_\pi(A_1,\ldots,A_k)+o_{L^2}(1),
            \qquad \|Y\|_4\le C j^{k/2}.                         \tag{6}
$$
The first error is bounded by a fixed inverse power. No time-zero multiplication by a single unsmeared contour is invoked.

Here are the details of the higher difference. On the regular reached patch use the same conditional marked expansion as in (3) of the quadratic calculation. The deterministic singleton product is evaluated on the genuine stationary lift. Terms containing more than $k$ perturbing records cost $C(P_j r/j)^{k+1}$ before multiplying by $X_l^{k/2}$. Terms containing a perturbing record of diameter more than $(1+\log j)^3$ are negligible, by exponential incidence and the bounded deterministic completion cost. For a term containing $h\le k$ remaining perturbing records, at most $h$ of the disjoint changed arcs can meet their slot sets, counting a fixed buffer for complete bins and end divisions. Records on selections missing an arc are identical in its two choices by restriction to whole bins and use of the same scalar history. The same is true of deterministic transports on common slots. Thus every other arc still supplies the difference of two deterministic subproducts on that arc. Open endpoints and several runs are estimated in the projective tensor norms before taking the trace. Each untouched difference costs $P_j r^C/\sqrt{X_l}$ by Taylor expansion on the local regular frame. The total for $1\le h\le k$ after scaling is therefore at most $C P_j r^{C(k)} X_l^{-1/2}$, using the $O(P_j r/j)$ incidence sum for each error. This argument first couples all the path choices, then applies the signed differences. It does not estimate separately the cancellations of numerical divisors of microscopic words.

In the deterministic term every changed subproduct starts at order one in the scaled connection, with factor $X_l^{-1/2}$. The leading product after scaling is the ordered tensor of the $k$ current differences. All other factors can be set to identity with error at most $P_j r^{C(k)}/\sqrt{X_l}$. The derivative of each changed arc difference is the square current up to the curl of a local filling in the sense of (7) of the quadratic calculation. Here the whole switched part is rigidly translated, so the error fillings after averaging have coefficients at most $C r^{-2}$, up to exponential distance tails, on a spatial region of diameter $C r$ and bounded effective time thickness. Indeed each site is hit with bounded weights by $O(r)$ of the $O(r^3)$ translates, with the same count at distance $n$ times a polynomial in $n$. Their squared coefficient norm is $O(r^{-1})$. By the curl kernel bound and the finite moment recurrence the linear error tends to zero by a power in every required fixed moment. The smoothed square currents themselves have bounded moments as in the frame calculation. The independent translations and the identical outgoing and incoming end conventions on each switch permit averaging each of these first-order factors separately. The ignored chart events cost less than any inverse power by the fourth moment on the averaged readings and the polynomial bound on $X_l$. This proves (6).

### Comparison with measurements separated in Euclidean time

Choose $k$ smooth weights of the type in (5) near the projections of the squares, at common time distance $D_0r$ on the upper side for a sufficiently large fixed $D_0$, with support radius at most $r$. Use orientation 12 for all these weights and for all the squares. Their contraction matrix against the $A_i$ is the scalar matrix $M$ times the colour identity. It has uniformly bounded inverse. To verify this, use the leading straight jet in the previous Fourier calculation or its differentiated kernel. In the latter convention the 12-to-12 curl kernel at a separation $z$ is
$$
       -c_l(\partial_1^2+\partial_2^2)|z|^{-2}
                                    +O(|z|^{-5}),\qquad c_l\asymp1 .
$$
This follows by cutting the symbol at low frequency, using the quadratic jet for the degree-zero term and summing the differentiated order-one remainder on dyadic annuli as in [the reached curvature difference](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#inverting-only-the-linear-part-of-the-equation). In two spatially bounded boxes with this temporal separation the leading term has one strict sign and magnitude comparable to $D_0^{-4}r^{-4}$. The masses of the fillings and of the weights are each comparable to $r^2$. Therefore the diagonal entries have a common positive lower bound after orienting the squares. The off-diagonal entries are arbitrarily small by taking the fixed mutual separations sufficiently large compared with $D_0$. All these contractions use common root paths; any changes of paths cost just the earlier polynomial Taylor errors.

Take the linear combinations $C_1,\ldots,C_k$ of the upper weights giving cross matrix identity with the $A_i$. Use the same combinations on the measured $\widehat C$ in (5), all brought to one base point at the upper time. All observations and hidden comparison frames used for this list can be kept at distance at least $c r$ in **time** from the signed polygons. In choosing the normaliser frame at this point take the auxiliary translates for the spanning calculation along a spatial line at its time. The supports in the derivation of (5) then have bounded multiples of $r$ for their temporal extent, allowing the choice of $D_0$ above.

For a tensor $Q$ evaluated on $C_1,\ldots,C_k$ write $Q^\circ(C)$ for the following polynomial. In the multilinear expansion, sum over disjoint internal pairs of its entries, contracting each selected pair against the negative of its own reached coefficient and leaving the other entries untouched. Include the empty selection. Then the actual moment recursion gives
$$
               \mathbb E[Q_\pi(A) Q^\circ(C)]
                      =\langle Q_\pi,Q\rangle+o(1).              \tag{7}
$$
Indeed a full contraction with any pair internal to the second tensor has coefficient zero by inclusion-exclusion. The two lists have the same size, and the identity cross matrix makes the all-cross term precisely the tensor inner product. The preceding fixed-order error estimates apply since all powers of $r$ are fixed before making $\delta$ small. The contractions commute with automorphisms since they use the trace metric. The superscript here denotes just a finite polynomial subtraction.

For a hypothesised outer label $\alpha\in\mathcal O$ at the base point of the upper measurements form the scalar
$$
                    Y\, Q_\pi^\circ(\alpha\widehat C).
$$
Choose any representative for $\alpha$; inner changes do not affect the tensor. If necessary clip the measured $C$ vectors in norm at a fixed small positive power of $j$ (before the polynomial) and clip $Y$ at a sufficiently large fixed power. The clips cost $o(1)$ in the means below by (6) and the moment estimates, choosing the power for $Y$ last. For $\alpha=\gamma[\beta_{h_x}]$ with fixed $\gamma\in\mathcal O$, the mean of the resulting statistic is
$$
                         \langle Q_\pi,Q_\pi\circ\gamma\rangle+o(1).
                                                                    \tag{8}
$$
The dependence of this assertion on the **same** measured data used for the frames matters. Condition first on $V_l$. The upper computation, including its comparison frame, and the signed polygon can be replaced by conditionally independent calculations at negligible cost by [the two-region comparison](../04-Wilson-RG/YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid) and [its all-depth version](../04-Wilson-RG/YM4_RG_Local_Sums.md#conditional-localisation-of-the-histories). Take a smaller positive power than the time distance for the buffer, retaining the intermediate levels of the upper computation. The comparison works using a rectangle enclosing the lower list with that time margin: in the cubical version one can split the fixed number of temporally separated regions by using a rectangular shell with the same polynomial sizes and buffers. The proof uses only the distance of the two surfaces and polynomial counts. One may use a common box for the entire lower template since its spatial diameter is a fixed multiple of $r$. All measured functions are bounded by fixed powers after clipping. The common $V_l$ variables used to transport the comparison data are held throughout. After disintegration (6) replaces the first factor by a quantity of bounded second norm. Only **now** replace the measured upper vectors by their comparison values, using (5), all the fixed moment bounds, and a reduced power for the upper clip. The surviving inner rotations cancel in the tensor. Equation (7) gives (8).

### Deciding the finite choice on a local patch

At a given output root consider every possible value of $[\beta_{h_{\rm root}}]$. Transport that candidate to the measuring sites by the relative discrete labels already obtained. On the simultaneous success of these labels the candidate differing by **left** multiplication by $\gamma$ arrives as $\gamma[\beta_{h_x}]$ at every such site. Thus the comparison of the mean scores for each $\gamma$ uses **local** random variables at the measuring sites, even when a candidate at the root uses long paths to compute them. The probability of any wrong relative label on the polynomial collection of paths is negligible.

Sum (8) over the fixed character and degree list. The true candidate has larger limiting mean than every other one: the difference is half the sum of squared norms of the changed tensors. To estimate this gap in one configuration use polynomially many translates in a polynomial box in units of $a_l$. We give the probability argument since a per-link error of one fixed power would be insufficient for later use.

The clipped scores for each fixed relative candidate have bound $C j^P$ for some fixed $P$. Take $j^{2P+4}$ translates separated by a sufficiently large fixed power of $j$ in those units. Each comparison site uses local readings and histories, including the true frame, within a smaller polynomial box. Complete the forward histories locally on disjoint enlargements at a negligible cost as in the repair estimate. The [microscopic shell bound (1) with its inner scale index in the prefactor](../04-Wilson-RG/YM4_Wilson_Shell_Decay.md#the-product-along-the-chain-of-microscopic-surfaces) gives pair covariance at most $j^{-3}$ after accounting for the two polynomial suprema, by taking the spacing power large enough. The templates are copied with identical mesh phase. Thus Chebyshev gives failure bounded by a negative power for a single collection. The comparison uses neither independence conditional on the candidate at the root nor a selected-law estimate for its mean.

Repeat that entire collection in $j$ polynomially separated boxes. Take a majority of the choices, transporting them with the measured discrete labels. For a fixed number of designated boxes the same [relative shell comparison used for the repair](YM4_Measured_Frames.md#making-large-errors-rare-on-a-slightly-coarser-grid) gives a constant times the product of the local failure probabilities plus negligible error. Take an extra sufficiently small fixed power in their separation ratio for this comparison. The factorial moment of the fraction of failures, or just choosing a fixed number of distinct boxes uniformly, makes the probability that half fail smaller than any inverse power. The number of boxes in this moment is chosen *after* the power requested. The spatial reach exponent in the construction is fixed independently of that choice. If $\mathcal O$ is trivial omit the whole finite decision.

Finally identify $\mathfrak h$ with $\mathfrak g$. For a measured normaliser edge $N_{xy}$ use
$$
                L_x\,\beta_{N_{xy}}\,L_y^{-1}
$$
with $L_x,L_y$ fixed representatives of the decided classes. On success this lies in $G_0$; take identity on a component mismatch. Indeed $L_x\beta_{h_x}^{-1}$ differs from identity by an inner change. The sign in the normaliser has disappeared. In these inner comparison frames the measured links are within a negative power of $j$ of the true adjoint links, outside negligible probability. The comparison in which the classes are supplied correctly has **bounded or logarithmic local reach** in units of $a_l$ apart from the $O(r^2)$ auxiliary region used to infer the Lie algebra. In applications containing a prescribed polynomial number of links one can use this comparison in the estimates and restore the measured choices afterwards by the negligible probability bound. No class of the true field is supplied to the estimator.

## Range of the comparison after fixing the class

For the next coarsenings the size of the auxiliary region in the preceding proof must be compared with the error exponent. In fact the adjoint accuracy just obtained can be taken to be $j^{-1/5}$ with $\delta$ arbitrarily small. In (5) the error *within* $\mathfrak h$ was needed only to bound the least eigenvalue on that subspace. In its orthogonal complement use the second line of (4). Each transported skew plaquette differs from an element of $\mathfrak h$ by at most $P_j (Br)^C/j$ in every fixed moment. This follows by Taylor in the true tree frame: a product of true adjoint transports contributes in $\mathfrak h$ to first order, every first-order perpendicular input uses the stated line of (4), and a frame error on a transported plaquette multiplies the deviation of that plaquette from identity. The error from replacing $Z^1$ by $Z^0$ is smaller. After the weighted sum and multiplication by $\sqrt{X_l}$ the perpendicular part in (5) thus costs $P_j(Br)^C/\sqrt j$. Take $\delta$ small enough that this is $O(j^{-2/5})$. Use the bounded moments for the components along $\mathfrak h$ and the gap as proved above. This gives projection and normaliser errors below $j^{-1/4}$ outside negligible probability. The same accuracy suffices for the individual orthogonal link comparison by (4). Smooth projections and the finite number of component choices prove the asserted power. In particular after an arbitrary sufficiently small power for the next block ratio has been chosen, one can take $2\delta$ much smaller than that power divided by $1500$, before choosing $\sigma$. The longer reach of the measurements making the discrete choice is only used when restoring their negligible error probabilities.
