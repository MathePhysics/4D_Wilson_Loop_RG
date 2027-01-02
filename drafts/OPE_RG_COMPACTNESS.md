# Quantifying the deterministic compactness step

This note supplies an explicit, nonoptimal Taylor cutoff in the top-level argument of [P, lines 1033–1062](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1033). It uses its two distinct folds. An input fold is used only in estimating a value. An output fold is used in representing the result in the marked norm. Only the second incurs a volume charge in that norm.

Fix the scalar block $M$, the ladder and the strict chart reserves of P and [I, lines 3116–3127](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3116). Keep one fixed sufficiently small tree coefficient exponent $\kappa>0$. Constants in this note may depend on these choices. We work with the **ordinary deterministic part** on the regular branch. The estimates for the other parts of the step are discussed separately in Section 5.

## 1. The estimate

Let $F$ be the ordinary top-level family at one root with norm $A=\|F\|_*$. Its total on passing data is gauge invariant and independent of the permitted auxiliary arguments, as in P. Put
$$
 J_n(F)=\sum_{j=0}^n\|a_j(F)\|_{E_{j,\kappa}}\; ,
$$
where $a_j$ are the Taylor coefficients of the total in the coordinate tree at identity. Let $a\geq1$ be a requested logarithmic accuracy. We obtain the following estimates.

* For a real stationary input of old defect at most $\delta/8$, the ordinary value is bounded by $e^{-a}A+C_n J_n(F)$ with $n\leq \exp(C(1+a))$.
* For the ordinary deterministic **output in the stored top norm**, after the split of [P, line 1039](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1039), the corresponding choices can be taken to satisfy
$$
 \|\mathcal T_{\rm top}F\|_*
       \leq e^{-a}A+C_n J_n(F)\;,\qquad
 n\leq\exp(C(1+a)^4)\;,\qquad
 C_n\leq\exp\!\big(C(1+n)\log(2+n)\big)\; .
 \tag{1}
$$
The second assertion pertains to the folded regular series and its exterior tail. The matching tails sent to level zero and the assignments at failures are not included in $\mathcal T_{\rm top}$. It is not a threshold for the whole interacting step. The proof takes the controls and the scalar construction as in P, without varying the blocking factor with the Taylor order.

## 2. The starting analytic ball

By homogeneity take $A=1$. Fold an old box of radius $S\geq1$ about the root, using repeated even reflections of the vertices and inversions on reversed links. The total on the repeated field is a function of finitely many links. On the real region of defects below $\delta/2$ it has local holomorphic extensions on link-log polydiscs of a common fixed radius, bounded by a fixed $C$. This is the regular chart property used at [P, lines 1046–1052](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1046). Indeed there is a uniform defect margin, the same argument is used at repeated occurrences of each physical link, and the record suprema are summable at the root. Take fixed real anchors locally. The totals agree on real overlaps, hence the extensions agree there by analytic uniqueness. A fixed reduction of the radius accounts for inverse links and changes of frame. Neither the number of links nor the number of repeated arguments changes the maximum displacement radius.

At the identity, restrict all independent link logs to $\zeta v_e$ with maximum direction norm at most one, allowing complex directions. The first $n$ coefficients of the restricted function, on a sufficiently small fixed disc, cost in sum at most
$$
 B_n J_n(F)\;,\qquad B_n=(C_\kappa(1+n))^{C(1+n)}\; .
 \tag{2}
$$
Here are details of the change to tree variables. In the lifted array the log of a based tree loop at distance $s$ is analytic and bounded on $|\zeta|\leq c/(1+s)$ by the local group logarithm and its path length. Its $j$th Taylor coefficient is at most $C[C'(1+s)]^j$ and it has no constant term. For a tensor of degree $l\leq j$, composition of $l$ such series in total order $j$ costs at most $C^j(1+s)^j$ at the maximum distance $s$, including the choices of positive integer degrees by composition. The spare tree weight pays for this factor since
$$
 \sup_{s\geq0}(1+s)^j e^{-\kappa s}
       \leq e^\kappa j!\kappa^{-j}\; .
$$
The identity with the tree expansion can be taken coefficientwise at zero by gauge invariance on the real diagonal, followed by complexification. For a repeated argument one can first truncate locations and then sum the absolutely bounded differentiated tails. This calculation does not require a common complex tree gauge on the infinite grid. It is uniform in $S$.

The tail on the disc of a quarter of the original analytic radius costs $C4^{-n}$ by Cauchy's inequality on each complex line. Consequently if $B_n J_n(F)\leq 4^{-n}$, the supremum on a fixed small polydisc is at most $C'4^{-n}$. Otherwise a crude uniform bound on the desired final value is at most a constant times $4^n B_n J_n(F)$. We keep these cases separate so that an interpolation power does not turn the final jet bound into a nonlinear one.

## 3. Propagating smallness on a real weak box

We need at most $C(1+S)$ successive analytic balls to get from identity to any real field of defect at most $\delta/8$ on the box, allowing changes of gauge. The estimate counts steps in the maximum link metric.

Fix the axial gauge of one coordinate on the open box. The normal links then equal one, and corresponding links of neighbouring tangential slices differ by a shortest log of size $O(\delta)$. Move the last slice onto the preceding slice by the short log paths of these links. Whenever several final slices have already been identified, move them **all together** in the next operation. The interpolation of a tangential plaquette differs from the linear interpolation of its two endpoints by $O(\delta^2)$, since its second derivative has two small log factors. Its endpoints are among the original slices. Normal plaquettes in the moving region are trivial or controlled by the one moving normal gap. Thus the defect stays below $\delta/2$ with a common positive margin, by the choice of $\delta$ in P. No $O(\delta^2)$ error is inherited by the endpoints of the next operation. Repeat in the other coordinates with the reduced array, keeping the collapsed directions repeated and their normal bonds equal to one. There are $O(1+S)$ moves in all. The real gauge changes can be made by simultaneous bounded paths at all vertices, by compactness and connectedness, or omitted by covariance of the analytic germs. Reflection of the box preserves the indicated defect bound.

The link-log length of each move is bounded independently of $S$. Take the step length small enough that a small polydisc at the next real centre lies inside the double polydisc at the present one. A strictly larger common chart of four times the small radius is available, by reducing the radius once. Ratios can be changed by fixed factors for transition between link-log charts. Three circles on complex lines gives a bound $C u^{1/2}$ on the double polydisc from bounds $C u$ on the small one and $C$ on the large one. Thus in the small-jet case of Section 2 the final bound on the folded input is
$$
 C\exp\!\left(-c n e^{-C_1(1+S)}\right)\; .
$$
This step uses no constants from a Cauchy estimate in a dimension proportional to the volume.

On the original old field the difference from the repeated fold costs $C e^{-c_2 S}$, since every changed record reaches the edge of the box. Choose $S=C_3(1+a)$ rounded up, then choose $n$ large enough to make the two terms together at most $e^{-a}$. It suffices to take $n$ of size $C(1+a)\exp(C_1(1+S))$. In the other case of Section 2 use the crude bound there. This proves the first assertion. In particular for the quantity $b_n$ of [the stationary-field test](OPE_RG_JET_OBSTRUCTION.md#1-the-claim-and-its-scope) the two arguments give, with changed constants,
$$
 c\exp\!\big(-C(1+\log(n+1))^4\big)
          \leq b_n\leq C(n+1)^{-c'}\; .
 \tag{3}
$$
The lower bound is for a supremum over the whole admissible test class. Neither bound is claimed sharp.

## 4. The stored complex chart

For the top output fold of radius $R$ use [P, lines 1037–1044](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1037). The outside differences in that identity cost $C e^{-cR}A$ already in the top norm. On a passing box the last sum is a single folded reading with weight at most
$$
 W_R=\exp(C_4(1+R)^4)\; .
$$
We need smallness on the **complex** stored chart, including for centres where a decision has just been made. By [P, lines 1056–1058](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1056) the all-pass expression with its decisions fixed is bounded by $C A$ on a larger chart. On a common small open set of the real physical arguments about the centre, it is the actual composition on a stationary input of defect at most $\delta/8$. The regular formula extends with the fixed decision across a test boundary by [I, lines 2519–2525](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2519). This is where the margin of the old defects and the independence of regular formulas from the decision threshold are used. No data at a failed test are varied.

We spell out the loss in continuing a small real bound to a smaller complex chart. Suppose the real bound on that neighbourhood is $u\leq1$ and the outer complex bound is one after rescaling. For a complex displacement in a sufficiently small polydisc, write it as $v+iw$ with real directions $v,w$. Restrict the function to $\zeta v+\tau w$. By choosing this polydisc small, the two-variable function is bounded by one for $|\zeta|,|\tau|\leq8$ and by $u$ on the square of real coordinates in $[-1,1]$. Its tensor Chebyshev coefficients have moduli bounded by both $4u$ and $4\cdot 6^{-i-j}$ at bidegree $(i,j)$. The second bound follows by substituting $(z+z^{-1})/2$ on the circles of radius six in each variable and using Laurent's formula. At $(1,i)$ the products of the two polynomials cost at most $(1+\sqrt2)^{i+j}$. Taking the geometric interpolation of the coefficient bounds with exponent $1/4$ on $u$ gives an absolutely summable majorant and value at most $C u^{1/4}$. This proves a complex estimate with no loss depending on the number of links. Three circles on lines out to the stored radius within the larger chart gives a bound $C u^\theta$ with some fixed $\theta>0$. The argument fixes the real auxiliary parameters throughout. Frozen links can be omitted from the directions.

First take $R=C_5(1+a)$ rounded up so the outside differences cost at most $e^{-a}A/2$. In the small-jet case of Section 2 apply Section 3 with requested logarithmic accuracy
$$
 a'=\theta^{-1}\big(a+\log(2C)+C_4(1+R)^4\big)\; .
$$
This pays the entire weight $W_R$ and leaves $e^{-a}A/2$ for the inside term. It suffices to use $n=\lceil C(1+a')\exp(C'(1+a'))\rceil$. In the large-jet case use the crude bound $C W_R 4^n B_n J_n(F)$ on the inside term. These choices give (1), increasing the constants once. The input radius $S$ from Section 3 is only a comparison radius inside this proof. Charging the volume of that box again in the output norm would give a different estimate.

## 5. Restoring the other levels

At each lower ordinary level a crude deterministic move to the next level has fixed bound at fixed $M$ by [P, lines 668–677](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L668). To clarify the order of the losses let $A_i$ be the old level norms, with level $s$ the top. Write $B_n'$ for the constant on the jet in (1) and $K_n$ for the largest norm of the jet extraction on a lower level. In replacing $J_n(F_s)$ in (1) by the jet of the total one pays at most $K_n\sum_{i<s} A_i$ in addition. Such a $K_n$ is finite by [P, lines 679–687](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L679). The mandatory part has zero jet.

For a given $0<\epsilon<1$ use $a=\log(8/\epsilon)+1$ and choose $1=\omega_0\geq\cdots\geq\omega_s>0$ with the following two conditions. For every $i<s$, let $C_i$ be the crude shift bound and require
$$
 \omega_{i+1} C_i\leq(\epsilon/8)\omega_i\;,\qquad
 \omega_s B_n' K_n\leq(\epsilon/8)\omega_i\; .
$$
First impose the first inequalities, then decrease $\omega_s$ further. The scaled ordinary shift is now small in the weighted norm, up to a fixed multiple of the **total** input jet. The matching tail returned to level zero is made small separately by taking its radius $R_1$ so $C_M e^{-c_M R_1}\leq(\epsilon/8)\omega_s$. The assignments to failures have a fixed cost after $R,R_1$ are chosen. Their smallness uses the extra mandatory price in [I, line 2106](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2106) and [P, lines 749–753](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L749). Finally the ordinary integrated error is small only after increasing the strength and depth for the already fixed weights, folding radii and any finite controls. This reproduces the fixed-order logic of the compactness step. In particular (1) is not a bound independent of $\epsilon$ for the equivalence of the weighted norm and the original norm.

With $\epsilon$ of order $M^{-D}$ the upper cutoff from this proof has $\log(1+n)=O((1+D)^4)$. The stationary-field example gives a lower bound of order $D^{1/4}$ on the logarithm of the required cutoff for the whole-ball estimate. The powers differ considerably. The conclusion common to both arguments is that the cutoff used to absorb a whole analytic record is a different parameter from the number of elementary legs in a physical polynomial through weight $D$. For the role of this distinction in the interacting estimate see [the detailed construction](OPE_RG_CONSTRUCTION.md).
