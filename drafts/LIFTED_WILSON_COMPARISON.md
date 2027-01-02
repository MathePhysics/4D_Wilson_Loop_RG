# The comparison on a constrained lift

28 December 2026

For a quotient $G=\widetilde G/\Gamma$ with finite central kernel $\Gamma$, the target [(601)](CONTINUUM_BUBBLE.md#L10014) uses the mass $L$ on the constrained lift. The following is a way to state [the square comparison (W)](WILSON_SQUARE_COMPARISON.md) for that mass. It uses the sparse correction construction in [the finite-volume manuscript](FINITE_VOLUME_MASS_GAP.tex#L235). The comparison remains a conjecture, including on the lift.

## 1. A transfer for the zero class

Use the tile spacing $B$ of the correction construction, in fine lattice units. The coupling and plaquette action remain those of the original projected theory. Work on tori tiled by $B$-cubes and use the acceptance event $\mathcal E$ from that construction. All microscopic lengths are taken large enough that the local correction boxes embed. Let $V_X$ be the number of sites of a torus $X$, and write $z$ for the nearest-centre two-cochain in any choice of bond lifts. The target mass before the bulk subtraction is
$$
        L_K(X)=|\Gamma|^3 Z_K(X)
           \Pr_{K,X}\big(\mathcal E,\ [z-c_{\rm b}]=0\big).
                                                                    \tag{L1}
$$
The factor $|\Gamma|^3$ matters in a purity ratio.

It is useful to average over the choices of local fillings. Choose a coordinate direction as time. Conditional on the projected links make the following choices in this order.

1. On each $B$-grid time face $S$, choose a tangential correction $c_S$ uniformly from the solutions of the face equation in [the correction lemma](FINITE_VOLUME_MASS_GAP.tex#L244), with its support restriction. These choices are independent on distinct faces. Use the same choice for the adjacent slabs.
2. In each closed slab choose uniformly from all two-cochains extending the prescribed end data, with $dc=dz$ in the slab and support in a fixed neighbourhood of its own marks. Use the same range for all slabs, large enough for the construction below. Make the slab choices conditionally independent.

Give a failed choice zero weight. On the accepted fields the choices are nonempty for every allowed pair of end values. Indeed extend the two end corrections by zero on other plaquettes to form $f$. The dual current of $dz-df$ has no edge crossing an end face. Its components in the slab lie in bounded boxes by sparsity. Fill them inside their boxes intersected with the slab and add $f$. The required neighbourhood is bounded in terms of the original ranges and the mark bound. The construction of $B$ can be made after these enlargements. Two resulting corrections differ by a closed cochain supported near the marks. Each component of the dual difference is a two-cycle in an embedded box and bounds there. In particular $[z-c]=[z-c_{\rm b}]$ for all choices on $\mathcal E$. The supports and the equations use only the projected links. In particular $dz$ is independent of the bond lifts.

Integrate over lifted links $V$ with normalised Haar measure. Impose $\zeta_p(V)=c_p$ for every plaquette, where $\zeta$ is the nearest-centre cochain of the actual lifted links. Include the above conditional probabilities. For a given choice of $c$, conditional on the projected field, the fraction of compatible lifts is zero unless $[z-c]=0$ and otherwise is
$$
       \frac{|Z^1(X;\Gamma)|}{|\Gamma|^{4V_X}}
           =|\Gamma|^{-3V_X+3}.
$$
There are $|\Gamma|^{V_X-1}$ exact one-cochains and $|\Gamma|^4$ cohomology classes. Thus multiplying the lifted integral by $|\Gamma|^{3V_X}$ gives (L1), independently of the choice of time axis. This uses [the lift count](FINITE_VOLUME_MASS_GAP.tex#L313) with zero twist. In particular no independent retuning on the cover is involved.

Use lifted spatial links and $c_S$ on each end face, with the face Haar measure times its conditional probability of $c_S$. Include the compatibility indicator for the tangential plaquettes on that face once in the measure. The one-slab kernel $D$ integrates the remaining links and choices. Its factors are

* the Wilson weight with the spatial end actions taken in halves,
* the acceptance tests of the tiles in that slab, the conditional probability of the slab correction and its remaining compatibility indicators,
* $|\Gamma|^{3B V_{\rm sp}}$ with $V_{\rm sp}$ the count of spatial sites.

Counting a boundary acceptance test twice is harmless for indicators. The kernel is real, pointwise nonnegative and bounded at fixed geometry. It is symmetric under reversal of the slab since reflection bijects both sets of cochain solutions and their uniform probabilities. The integration over the face measure at a join shares the end data exactly once. For a time period of $2lB$ steps, the lifted mass is therefore
$$
             L_K(X)=\operatorname{Tr}\mathsf T^l,\qquad
                              \mathsf T=D^2\ge0 .                \tag{L2}
$$
The square is important. Pointwise nonnegativity of $D$ alone does not imply operator positivity. The discrete cochain on a face is forced by the lifted face links on the support of its measure. Gauge transformations at that face lift to changes of integration variables in either incident slab and preserve the constraints. Thus the nonzero kernel is invariant under the separate lifted site gauges. All the assertions in this paragraph concern finite integrals.

## 2. The correlation inequality

For example use spatial sides $R_j=16uL^j$, short time $R_j/4$ and sufficiently late cutoffs. The spatial count is a multiple of $16B$ since $B$ is a fixed power of $L$. Hence the short period and both halves consist of whole steps of $\mathsf T$.

Take the partitions in (W) of the complete lifted configurations on the two opposite faces modulo site gauge. Restricting them to functions of the projected face links could miss the relative centre data. Use the normalised law of (L1) realised by the lifted integral **with the time-face correction rule**. For the square choose, for instance, a real normalised character of the projected field in a nontrivial representation. Replace the reference separation $a_q$ by $2a_q$ and take test separations $s_k=2uL^k$. These changes ensure integer transfer powers in (L2). For $L^h>8$ one has $2s_k\le R_j/8$ for $0\le k\le j-h$.

With these choices (W) implies the desired bound exactly as on the ordinary torus. The normalised square correlation is nonnegative and decreasing up to half the period, so the same disjoint-interval sum is at most one. The kernel of the half period is nonnegative and its square gives the full transfer. The overlap argument now yields
$$
 (1-d)^4\le
   \frac{L_K(2t,4t,4t,4t)}{L_K(t,4t,4t,4t)^2},
      \qquad t=R_j/4.                                          \tag{L3}
$$
On a common extraction the right side tends to the ratio in (601). The accepted and corrected sectors are taken on that extraction. The multiplicative bulk subtraction cancels. This argument proves the sufficiency of the lifted comparison. It does not require or assert nontriviality of a fixed lifted square on every sector.

## 3. Half translations on the lift

For the [half-translation proof](HALF_TRANSLATIONS.md) take all lengths to be compatible multiples of $B$ and use spatial translations by one tile. Three points ensure that the character estimate used there still applies.

* Translations by $B$ and independent coordinate reflections preserve the measure on the faces and the slab kernel. The sets of solutions of the correction equations are permuted with their signs and orientations. The uniform choice avoids a preferred origin. A largest eigenvalue has a nonnegative eigenvector, by taking the modulus in the operator norm variational bound for the pointwise nonnegative kernel. Averaging such a vector over the finite group of spatial symmetries gives a nonzero invariant eigenvector. One may remove just this vector and include any other top eigenvectors among the remaining weights.
* Every shifted torus used in (T2) is a quotient of the same grid by the indicated integer period lattice. The shifts are multiples of $B$. Its shortest nonzero period in the maximum norm is at least the shortest of the unshifted lengths, so the local correction argument applies when these lengths are large. The acceptance test is the same product over tiles after the change of generators. The condition that the corrected cohomology class vanish is intrinsic to this torus. Equation (L1) therefore gives the same shifted mass in both cuts. Equivalently, closing the slabs with a shift inserts the spatial translation in their trace.
* In each doubled direction the translation group has order $2R/B$ if $R$ is measured in fine steps. Take $R/B$ even, so an odd character under translation by $R$ has distinct opposite momentum. The multiplicity argument in (T3) applies with momenta in tile units. The explicit counts in §2 meet these requirements.

Hence (T1) applies to the compatible lifted traces as well. The ordinary sum over magnetic classes is recovered separately by [(599)–(601)](CONTINUUM_BUBBLE.md#L9972). Purity on the lift does not imply single-state dominance of the ordinary trace in a quotient theory.

## 4. An alternative with ordinary square measurements

There is also a version of (W) with a converse on the lift. Use the complete lifted face events on the left and the **ordinary** square correlations on the right. The two measurements are now in different laws on the same geometry. Use the spatial sides of §2 and the original reference and test separations in (W). The proof by disjoint intervals still applies, since (L3) only requires that the short time consist of an even number of steps of $\mathsf T$.

Assume an initial compatible lifted box of side $R_{\rm in}$ has quarter-period purity with cutoff lower limit at least $0.65$, on a common extraction. Keep that extraction throughout. By (T6), at spatial sides $S=2^iR_{\rm in}$ the excited sum in the lifted half-period trace is at most $A\rho^{2^i-1}$ with $A=0.0854$, $\rho=0.0813/A$. The same argument works with a compatible initial approximation to $R_{\rm in}$ whose physical length tends to $R_{\rm in}$.

At each cutoff use the bulk pressure of $L_K$ along cubical multiples of $2B$ to normalise **all** masses in this paragraph, writing them as $L'(X),Z'(X)$. The pressure exists by monotonicity in each side from (L2) in the four directions. A product of sufficiently small link balls about identity bounds it below at fixed cutoff. The [four pressure drops](SINGLE_EVENT_INEQUALITY.md#L109) apply in steps of $2B$ with this normalisation. For $R=R_j$ choose $S$ between $R/18$ and $R/9$ as in Part W. Thus $1\le L'(X)\le 1+O(e^{-\sigma R})$ whenever all sides are multiples of $2B$ between $S$ and $6R$, for some $\sigma>0$. Indeed the log is bounded by $(6R/S)^4$ times the subtracted log mass of the cube of side $S$. This uses only the lifted bulk. No equality of the ordinary and lifted bulk pressures at fixed cutoff is required.

Consequently $d^2=O(e^{-\sigma R})$ on the lift by the two-copy estimate. The ordinary square has the nonzero second difference in §4.2 of [the square comparison](WILSON_SQUARE_COMPARISON.md) by the reflected product on the same rectangle, without a purity assumption on the ordinary trace. Section 4.3 there proves the converse. For a general projected group one can use a nontrivial irreducible character and its complex conjugate in the two-point function. The transfer expansion pairs the two conjugate orientations using the real kernel.

## 5. What happens to the ordinary spectrum

Let $g=|\Gamma|^3$, $Y=2_0X$ and $r_i(X)=L'(2_iX)/L'(X)^2$, with $2_i$ denoting doubling of side $i$. Use the [character and averaging comparisons in (600)](CONTINUUM_BUBBLE.md#L9989) with the acceptance indicators kept. They give
$$
 g L'(X)r_0(X)\big(r_1(Y)+r_2(Y)-1\big)
 \le Z'(X)\Pr_X(\mathcal E)
 \le gL'(X).                                                   \tag{L4}
$$
For clarity, set $W_X(c)=gZ'(X)\Pr_X(\mathcal E,[z-c_{\rm b}]=c)$. For any normal direction use $\alpha$ for tangential periods and $\tau$ for the others. Write $L_\alpha(X)=W_X(\alpha,0)$ and $Z_\alpha(X)=g^{-1}\sum_\tau W_X(\alpha,\tau)$. The [character powers](FINITE_VOLUME_MASS_GAP.tex#L557) give $L_\alpha(2_iX)\le L_\alpha(X)Z_\alpha(X)$ by domination by the trivial character block. This uses the half-period kernels with the common end data, for which $\ell/2$ is a multiple of $B$ in each direction. Reflection gives $W_X(c)\le L'(X)$.

On $Y$ set all temporal labels to zero and denote $W_Y$ by $w(a,b,c)$ on the three spatial labels $12,13,23$. At fixed $a$ the Fourier coefficients in $(b,c)$ are nonnegative by reflection in direction three. With uniform averages this gives
$$
 \mathbb E_{b,c} w(a,b,c)
 \ge \mathbb E_b w(a,b,0)+\mathbb E_c w(a,0,c)-w(a,0,0).
$$
Average over $a$. For the first term also averaging over the period $10$ can only lower the answer by Fourier positivity in direction one. This gives $Z_0(Y)$ for that normal, at least $r_1(Y)L'(Y)$. Use direction two for the other term and $w(a,0,0)\le L'(Y)$ for the subtraction. The result bounds $\sum_\alpha L_\alpha(Y)$ from below, using time as normal. Its upper bound is $L'(X)\sum_\alpha Z_\alpha(X)$. This proves (L4). All volume factors in this reasoning cancel between a double and two copies.

For $X$ with spatial side $R$ and times $T/2,T,3T/2$, where $T=n a_K$, the boxes in (L4) lie in the range just estimated. Sparsity gives $\Pr_X(\mathcal E)=1-o_K(1)$ at each fixed $j$. Hence the three ordinary traces are $g+O(e^{-\sigma R})+o_K(1)$. For the ordinary weights $v_i$ at time $T/2$ in these bulk units,
$$
 \sum_i v_i(v_i-1)^2=O(e^{-\sigma R})+o_K(1).
$$
The total weight below $1/2$ is of this order, and there are exactly $g$ other weights for large $j$ and sufficiently late cutoffs, each within $O(e^{-\sigma R/2})+o_K(1)$ of one. After division by the largest weight the transfer at all times between $T/2$ and $R$ differs in trace norm from the rank-$g$ projection by the same latter bound, since $R/T$ stays bounded.

This rank-$g$ statement is the input to the [two-insertion argument following (245)](CONTINUUM_BUBBLE.md#L4283). When $g>1$ the first spacing may collapse. The ordinary trace beyond the $g$ leading levels is the part that has to be small.
