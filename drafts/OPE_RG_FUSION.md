# Combining insertions at the scale of their separation

This note supplies the proposed estimate behind [the YM₄ OPE](OPE_YM4.md). We give the argument at the cutoff with the original probability. The main new step is to turn a finite product into one scalar source at a joining grid without losing the terms connecting its members. We use [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex), including its marked estimates, as a mathematical input. The [regrouping proof](OPE_REGROUPING.md) details the simultaneous change in Sections 3–4, including the extra cost of a long Wilson slot set and the comparison on smaller exponents. The two adjustable rates are addressed separately in Sections 2 and 5. There is no hypothesis of a convergent OPE.

## 1. Geometry and units

Use the notation and geometry of [Section 1](OPE_YM4.md#1-the-question). Work in units $u=1$. Write $h_j=L^{-j}$ and $M=L^n$ for the fixed straight block. A product reads $m$ point fields of weights $d_i$, with $\sigma=\sum_i d_i$, and $p$ complex characters or conjugates divided individually by their means on $T_0$. Empty subfamilies are allowed. All constants below may depend on the finite input, the compact rescaled configuration window, the output bound $D$ and a loss $\epsilon>0$. Later estimates can use the same scalar history and different linear controls for different isolated sources. No control changes the bare coupling, the probability denominator or a Wilson divisor.

Translate the expansion centre to zero and choose a common grid $q$ with
$$
 B\leq \rho/h_q\leq M B\;.
 \tag{1}
$$
For the loops $q-Q$ is in a fixed finite range. Use the common closure grid for all cycles, taking $B$ large enough for the geometry in [P, Section 5.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L821). Choose it also large enough that point separations and their distances from every contour, in grid $q$ units, dominate the fixed support and rounding requirements of P. Thus the entire pattern occupies a **bounded** set of $q$-cells, possibly very large. At $i$ elementary steps above $q$ the lower bound on the separations in the corresponding units is $c B M^i$, with harmless changes at a bounded preliminary ratio. Point positions at the microscopic scale may be approximated by rounding them to sites. Each is followed by the moving roots of P down to $q$. The bounded offsets do not change these estimates after reducing $c$.

For a given output bound $D$, fix the comparison end $f$ sufficiently fine for all the estimates used at that bound. In defining the coefficient vector we always match at the **same** $f$ on the cover, including when a cell norm will eventually be tested at a finer end. Take $q$ in its progression, $k=(q-f)/n$. When measuring a cell of side $b$ use a compatible stop $j\geq f$ with
$$
 b/h_j\asymp B_1,\qquad l=(q-j)/n,\qquad
 M^{-l}\asymp\rho/b.
 \tag{2}
$$
Here $B_1$ is fixed sufficiently large, and $b\geq C\rho$ so $j\leq q$. First fix the rates and support margins, then $B$, then $B_1$ and $C$. For a fixed cell outside this small range pass to a smaller fixed cell. The centre can be aligned on the retained array by translating the whole pattern, and, for a general location within a cell, by P's [individual subcell inequality](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1354). The centres of all sixteen reflected patterns may be taken on retained vertices. The original physical observable always consists of actual translates or reflected conjugates of the initial words and fields.

## 2. Cost of each incoming point

The bound needed **at** $q$ is
$$
 \|F_{i,q}\|_{\rm lev}\leq C_\eta h_q^{-d_i-\eta}
 \tag{3}
$$
for arbitrary fixed $\eta>0$ at late cutoffs for fixed $q$. One also needs a fixed geometric allowance per earlier step. Using the exponent $1/6$ as printed in [P, Section 18.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2493) without a refinement would lose a fixed fraction per point. Here is how to avoid this loss.

For an input of weight $d$ choose $0<\eta<1/8$. In the moving-root argument of [P, Sections 18.1–18.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2432), the inverse of the physical map of a word of length $k_0$ costs $C M^{k_0 d}$. The bound on its adjusted stable part before the lower blocks is $C(1+k_0)^{4r} M^{-k_0(d+3/4)}$ at each of finitely many Taylor degrees $r$. Take $k_0$ large enough to replace the intermediate physical exponent $d+1/10$ by $d+\eta/2$, keeping the stable target $d+1/2$. With the same choices in the stated order of P, namely the jet and level weights for these finite words and then the minimum initial depth and the minimum strength, the two inequalities of P (7.5) yield per word
$$
 b_2=M^{k_0(d+\eta)},\qquad a_2=M^{-k_0(d+1/3)}.
$$
The needed strict margins are $M^{k_0(d+\eta/2)}<b_2$ and $a_2 b_2<1$. If necessary take a finer reference end for this estimate. The input field keeps its original normalisation. The bounds for a fixed reference exterior observation at the new end follow from the original aligned cell estimate and the time gaps, [P, lines 1433–1442](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1433) and [2508–2512](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2508).

In this argument the initial physical stencil can cost $C b_0^N$ with $b_0=M^{k_0(d+1/8)}$, for $N$ words down to that fixed end. We cannot replace $b_0$ by $b_2$ at the input. Instead the transverse part at $s$ words above the end is bounded by $C a_2^{N-s} b_0^N$. The end reading is bounded by the exterior argument of P (8.4), since $a_2 b_0<1$ and the end test is bounded. The backward allowances in that argument follow first with the cruder pair $a_2,b_0$ since the inverse bound is smaller than $b_0$. Inserting the transverse estimate once more in the physical recursion with $b_2$ gives the full estimate
$$
 C b_2^s+C a_2^{N-s} b_0^N
                 \sum_{t=0}^{s-1} b_2(a_2 b_2)^t.
 \tag{4}
$$
Indeed the term $t$ steps further towards the end has the factor $a_2^t$ in its transverse error and costs $b_2^{t+1}$ on pulling back. At the position of the fixed grid $q$, the second term tends to zero as $K\to\infty$. Above $q$ it grows at worst by $a_2^{-1}$ per word. Bounded incomplete words are absorbed into constants. This proves (3) and the required earlier allowance, with no claim for a joint limit $q\sim K$.

These are estimates on the isolated adjusted marks. Before closure, each of their insertions uses a parameter of its own. The linear controls are computed for the respective single histories and inserted before exponentiation as in [P, Section 7.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L988). At the same step their differentiated output links miss each other's supports of dependence in the noise by (1). Indeed those derivatives hit only the output polynomial and the specified output chord, with the previous links and seeds held fixed. Microscopic observables are earlier factors. Thus the latest-noise integration gives the physical product even when controls of different word lengths are used. A change of controls below $q$ is permitted by this same argument.

## 3. The product at the joining grid

Choose $\eta$ in (3) sufficiently small that the product of the point units at $q$ is bounded by
$$
 U=C\rho^{-\sigma-\xi}
 \tag{5}
$$
for a given small $\xi>0$. Each closed contour costs a fixed constant in these units by [P, lines 821–843](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L821) and the individual reference comparison in [P, lines 3207–3214](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3207). This uses unscaled norms, with no power of the inverse coupling from a switch difference. On earlier grids use the point units of (3) times a common geometric allowance $R_0^i$ absorbing (4). For the local cycles use the cover divisors on the quotient as well. The [normalisation argument](OPE_PERIOD_COMPARISON.md#5-iteration-and-physical-normalisation) explains how this differs from using quotient factors and then restoring their ratios.

The estimates for simultaneous slots up to $q$ are precisely the ones before the last integration in [P, Sections 5.4 and 19.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2574). They require a lower bound on separation and local incidence in grid units, and the stepwise ratios of the point units. They do not use a uniform lower bound on the physical distance. To see the uniformity, a connected contribution joining two selected constituents pays $e^{-c B M^i}$ at depth $i$ by the spare support exponent. The change of units in one step costs at most $R_0^m$ times a fixed factor. The mixed packing estimate applies with a fixed multiplicity of slots. At $q$ even the total number of remaining path slots of this pattern is bounded by (1). We have not integrated the terminal unmarked density. In particular no inverse power of its small total mass occurs here.

### The algebraic operation

For clarity work in the commutative algebra of scalar source variables $z_i^2=0$ and failure labels $u_p^2=0$. Before closing a loop include the open slots of I as in P. Close each selected cycle by extraction of all its slots in the exponential, taking the trace with its numerical multiplier, and let a scalar $z_i$ represent this whole cycle. This is [P, lines 827–831](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L827), now retaining all point variables. Every selected interval is used once. No trace of an open subword is introduced. Write the scalar logarithm after this step as
$$
 A(u)+\sum_{\varnothing\ne J\subseteq I} z_J H_J(u),\qquad
 z_J=\prod_{i\in J}z_i ,
$$
where $I$ indexes all constituents of the pattern. The common scalar density outside the exponential in P (5.1) is suppressed. In the following formula the $H_J$ include the ordinary part and all nonempty failure labels. Define
$$
 H_X(u)=[z_I]\exp\!\left(\sum_{J\ne\varnothing} z_J H_J(u)\right)
       =\sum_{\pi\in{\rm Part}(I)}\prod_{J\in\pi} H_J(u).
 \tag{6}
$$
Thus the new logarithm for a single pattern is $A+z H_X$. For two points the answer is $H_{\{1\}} H_{\{2\}}+H_{\{1,2\}}$. In particular the second summand must be kept even though the two points were originally distinct. The proof of (6) consists in taking the full or empty selection of each pattern **in the exponential**. For one pattern the result is $e^A(1+z H_X)$. It gives the same selected density after extraction of the actual failures. There is no division by a possibly vanishing coefficient of $e^A$.

For several patterns in different cells use this selection simultaneously, then take the logarithm in the new variables. A partition of the old labels joins two new variables if some old block meets both groups. Partitioning again by the connected components of this incidence relation gives exactly the exponential in the new variables. Hence the mixed terms in the new logarithm still contain a connection between the corresponding cells. The same proof applies to an ungrouped spectator. For example for two groups $\{1,2\}$ and $\{3\}$ the new mixed entry is $H_{123}+H_{13}H_2+H_{23}H_1$. The terms $H_{12}H_3$ and $H_1H_2H_3$ cancel against the product of the two new single entries. Here subscripts abbreviate the corresponding label sets. Repeated failure labels give zero on both sides of the identity.

### Norm and weak identities

In each term of (6) join the old roots to zero by fixed paths in grid $q$. There are only boundedly many paths of bounded length. In the bottom sum norm the support weight of a union is at most the product of the individual support weights times the cost of the paths. The disjoint failure prices multiply. In the open computation one must charge up to $M^2$ separately for the resulting nonshort slot set, as in [the regrouping estimate (3)](OPE_REGROUPING.md#2-norm-of-the-regrouping). The finite partition count depends only on the given geometry and number of slots. Thus
$$
 \|H_X\|_{\rm lev}\leq C U .
 \tag{7}
$$
Here we use a bottom scalar rate and chart radius inside the margins for all the incoming families. As in [P, lines 626 and 833](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L626), reserve the fixed losses from common rates **before** choosing the large straight block. For mixed entries store the final output at $q$ with a spare exponent before charging the paths. Only the finite cost of attaching bounded paths depends on the pattern. The unmarked transition, including its masks, does not change. For the existence of the needed fixed multiples see [I, lines 3104–3114](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3104). The subsequent single-source step uses the ladder starting at this weakest reserved scalar rate. All these choices can be made together with the mixed estimates by taking one finite extra margin. One may take the entire ordinary total at level zero at the join, retaining its mandatory part with the ordinary stored failure price.

On completely passing data the ordinary total is independent of the auxiliary choices. Indeed at finite volume the selected physical density with the earlier adjustments divided by its unmarked passing density is precisely (6) at $u=0$. It is gauge invariant by the transformations of each closed colour contraction and each adjusted scalar insertion. Equality and auxiliary independence pass to the cover by the short-record comparison below. The selected ratio refers to the adjusted density at the stop. The original unadjusted conditional density need not equal it. It is their full physical integrals which agree by the latest-noise argument. No invariance of a separated matrix entry before closing a path is used.

## 4. Comparison with the cover before and after the join

Two estimates are needed. Terms involving different patterns must be small, and the **single-pattern** value must agree with its cover value up to an error exponentially small in the period. The first estimate alone would not give the second, since a block joining two members of the same pattern could be large on the scale of the requested OPE error.

Let $N$ be the period in joining-grid units on a shortened array. Suppose each pattern has diameter at most $A$ in these units and the distance between pattern supports, including periodic images, is at least $H$, with $N\geq 4A+H$. In the application $A$ is fixed, $H\geq c B_1 M^l$ and $N$ is comparable to $B_1 M^l$. For a finite set of patterns and after division by the individual units (5) the bounds needed at the join are
$$
 \|\delta H_X\|\leq C e^{-cN},\qquad
 \|H^{\rm new}_J\|\leq C e^{-c H}\quad (|J|\geq2).
 \tag{8}
$$
All constants allow the fixed enlargement by $A$.

Apply the [one-sided period comparison](OPE_PERIOD_COMPARISON.md#1-the-comparison-to-prove) to one pattern alone, with the preimages of the bounded collection of its final bins and with all its scalar labels. The diagram at depth $i$ has diameter bounded by $C M^i A$ in a period comparable to $M^i N$. The lifting box locates the old records but is never added to all their supports. Every cover assignment and each numerical bin divisor is kept fixed on the quotient. At a step from $i+1$ to $i$ the additional weak list has bound
$$
 E_i\le C_0 E_{i+1}+C_0 e^{-c M^iN}.
$$
The proof uses the raw logarithm on the weak input and the two sums for bin filling with fixed factors. No weak discrepancy is sent through the top jet operation. The uniform sum of this recurrence is $O(e^{-c'N})$. At the last grid the closure and group polynomial are bounded in the indicated units, which gives the first part of (8). Here the cover divisor is already used, so there is no additional conversion from a quotient divisor.

For the second part include all other groups and any spectator slots on the actual period. [The estimate on their connections](OPE_PERIOD_COMPARISON.md#6-adding-other-cells-and-a-long-spectator) uses the path from one family to the other in the enlarged weak exponent. After grouping at least one such path survives in each mixed term. The fixed costs give $O(e^{-cH})$. These are bounds before evaluating the physical probability. They hold for the full mixed diagram and require no comparison of an individual path with a path of a different shape.

## 5. Approximation by the polynomial space through weight D

The first omitted weight can be kept explicitly in the estimates. Use [P, Sections 7.3–7.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1069) at $\Delta=D+1$. Match only the readings through $D$. The diagonal multiplier of the extra row is $M^{-\Delta}$, and P already gives a strictly smaller bound on the remaining directions. This yields, for any fixed $0<\zeta<1/4$, the rates
$$
 a_1=M^{-D-1+\zeta},\qquad b_1=M^{D+1/8}\;.
 \tag{9}
$$
Here $a_1$ controls the error per forward step and $b_1$ the inverse on the matched section. In particular $a_1b_1<1$. P at $\Delta=D$ with its original rates would give the positive gap $1/4$, already enough to reach any prescribed power by choosing a sufficiently large finite truncation.

### Keeping the last physical row in the error

Write the reading through $\Delta$ as $(p,h)$, where $p=\pi F$ contains the weights through $D$ and $h$ has weight $\Delta$. Write $w$ for P's remaining norm at $\Delta$, including its small multiple of the full level norm, and $N(F)=|h|+w(F)$. Choose $a_*$ strictly between $M^{-\Delta-1/3}$ and $M^{-\Delta}$. For arbitrarily small fixed $\delta>0$, the inequalities of [P, lines 1071–1099](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1071) give, on an ordinary adjusted step $T$,
$$
 \begin{aligned}
 |\pi TF-\mathcal D_{\le D}p|+|h(TF)-M^{-\Delta}h|
    &\le \delta (|p|+N(F))\;,\\
 w(TF)&\le a_* w(F)+\delta (|p|+|h|)\;.
 \end{aligned}
$$
All rows here belong to the same controlled evolution at $\Delta$. The reading $\mathcal D_{\le D}$ multiplies weight $d$ by $M^{-d}$. Empty rows can be omitted.

We need a graph over $p$ whose microscopic input is exactly the span through $D$. To verify the initial slope, restrict the bare column in [P, lines 1155–1165](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1155) to these weights. At the first controlled grid its deterministic $p$ matrix is triangular by ordinary degree and, within a diagonal block, triangular by weight with invertible diagonal. Deleting the last weight from rows and columns preserves both facts. The inverse is bounded through the fixed initial steps. In particular $h$ on this normalised section is bounded but need not vanish.

Within each ordinary degree give the $h$ row a sufficiently small fixed weight. The deterministic physical diagonal preserves each weight exactly at finite depth [by the sampled readings](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1151), so this introduces no large same-degree transfer from $h$ back to $p$. Choose the multiplier of the nonphysical jets small enough also for the transfer from $h$ to these jets. Then decrease the successive ordinary-degree ratios to control the strictly triangular terms of the step and the initial section, and finally decrease the full-norm multiplier. As in P the initial depth for the complementary diagonal was chosen first. With all these weights fixed, increase the minimum strength and cutoff to absorb the integration errors and the switch of readings. This gives the displayed bounds and initial slope $N(S p)\le |p|$, with $\pi S=1$. The choices use only finitely many degrees at this $\Delta$.

For clarity, put $a=M^{-\Delta}+2\delta$. The two inequalities imply
$$
 N(TF)\le a N(F)+2\delta |p|\;.
$$
If $S$ has slope at most one, the matrix $D_S=\pi TS$ differs from $\mathcal D_{\le D}$ by at most $2\delta$. Take $\delta$ small enough that
$$
 \frac{M^D}{1-2\delta M^D}\le b_1\;,\qquad
 (a+2\delta)b_1\le 1\;,\qquad a+\delta\le a_1\;.
$$
Then $S'=TS D_S^{-1}$ has the same slope bound. For $\pi e=0$,
$$
 N((1-S'\pi)Te)\le N(Te)+|\pi Te|\le a_1 N(e)\;.
$$
This proves (9) using the original controls at $\Delta$. No spectral estimate at a new threshold is required. The extra row enters no subtraction.

### Matching the low readings

Propagate this microscopic section up to the join and onwards to $f$ on the cover. From $q$ count forward steps by $i$. For the single $H_X$ of (7) write $F_i=S_i p_i+e_i$, with $\pi e_i=0$. Put $D_i=\pi T_i S_i$ and $t_i=\pi T_i e_i$. Then
$$
 p_{i+1}=D_i p_i+t_i\;,\qquad
 |t_i|+N(e_i)\le C a_1^i U\;,\qquad
 \|D_i^{-1}\|\le b_1\;.
$$
The map from the bare span through $D$ to $p$ at $f$ is invertible by the initial triangularity and these stepwise inverses. Match $p_k$ by the unique member of that span. Write it as $F_K(v_{D,K})$ in P's simultaneous physical basis, which spans the same microscopic space by [P, Section 13.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1998). The vector is common to all periods since the cover calculation and the reference divisors use common numbers. Its boundedness in physical coordinates will follow by testing the signed difference in Section 6. We need no uniform inverse from the end readings to bare coefficients.

The matching section leaves $e_i$ unchanged. From the terminal zero difference its physical-coordinate error at step $i$ is
$$
 -\sum_{s=i}^{k-1}D_i^{-1}\cdots D_s^{-1} t_s.
$$
Its norm is at most $C U b_1 a_1^i/(1-b_1 a_1)$. Thus the entire error at step $i$ costs $C U a_1^i$. At step zero the **matched** polynomial itself has norm at most $C U$ by (7) and subtraction. Before $q$ its earlier history costs $C U b_1^i$ at $i$ steps above $q$. The backward bound on the mark includes the initial transient by the bounded starting inverse of P (Section 7.5). This last inference would fail if one only bounded the final polynomial coefficients and multiplied separately by a microscopic field norm.

## 6. Testing the difference in a cell

Use $l$ steps from the join to the actual stop $j$ of (2). Set the terminal unit to $t=U a_1^l$. At $d$ steps above $j$ take units $C R^d t$ with $R$ a sufficiently large fixed constant, at least $\max(a_1^{-1},b_1,R_0^{m+1})$. Before closure we allow separate units for the incoming constituents. In each copy we take either the whole input cluster or the one matched polynomial, never both. At $q$ take the signed difference of the singles in the new logarithm. This is legitimate because the one source parameter per cell is square-zero. For a mixed coefficient take the corresponding signed sum of choices by multilinearity.

Every period correction or coefficient linking cells at the join, in the new units, costs at most
$$
 C\exp(C'(1+l)-c B_1 M^l)
 \tag{10}
$$
by (8). The fixed number of copies and the price $a_1^{-l}$ per copy suffice even without using the factor $R^l$ in the units at $q$. Using the factor removes the term $C'(1+l)$ up to a constant by [the regrouping estimate (9)](OPE_REGROUPING.md#5-distinct-groups-period-copies-and-spectator-paths). There is no $a_1^{-k}$ loss in (10). Taking $B_1$ large makes (10) admissible also at $l=0$. Continue from the joining grid with [P, Sections 5.4 and 7.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1113). The isolated errors have the stated units by Section 5. Earlier labelled errors are propagated by the bounded weakest-norm estimates and new ones pay the separation. The argument of P (5.5)–(5.6) gives bounded terminal marked coefficients in these units.

Throughout, the later adjustments are actual divergences in the *next* output noise. All earlier variables, including the selected polynomial of failure labels at closure, are then held fixed. Take a latest adjustment in a term of the integral. Each other adjustment at that step has its differentiated bonds disjoint from this one by the chosen terminal margins. Its integral vanishes conditionally. Repeating the argument removes the later changes. Expanding (6) back to the original selections then removes all earlier changes by Section 2. This justifies the use of the physical denominator and of an actual product of differences in the sixteen cells. Intermediate products of separately conditioned densities would not have this property.

Shorten to side $2b$ as in [P, lines 1304–1319](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1304). At the terminal grid counts are bounded. After cancelling the extensive scalar vacuum the absolute numerator is bounded by $C t^{16}$ by coefficient extraction on the finite array. The mass below costs at worst a fixed power of $1+X_j$ by a passing product ball. The shortening pressure costs a further power of $2+j$ as in [P, lines 2104–2113](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2104). Here $X_j$ denotes the scalar strength. It grows polynomially in $j$ by P, Lemma 4.1. Taking the root gives
$$
 \mathfrak n_{K,T,b}\big(X_{\rho,K}-F_K(v_{D,K})\big)
    \le C(2+j)^C \rho^{-\sigma-\xi}(\rho/b)^{D+1-\zeta}.
 \tag{11}
$$
The assertion holds at late cutoffs for fixed $\rho,b$. Since $j\leq C+q$, $b\leq1$ and $\rho\asymp h_q$, take $\xi+\zeta<\epsilon$ and absorb the polynomial in $q$ into the remaining power. This gives (4) of the main note for the matched vector. The same proof using only the grouped insertion at $j=q$ gives its raw cell bound at widths comparable to $\rho$ with sufficiently large fixed ratios.

The bound (11) is on actual microscopic functions. In particular it controls tests against the finite list of reflected witnesses on $T_0$ by the mixed chessboard inequality at a fixed margin. Let $G_K$ be their matrix against the physical fields through $D$ in the orthonormal basis of [the main note](OPE_YM4.md#3-one-coefficient-system-for-every-truncation), and let $c_K$ be their readings on $X_{\rho,K}$. Then
$$
 |G_K v_{D,K}-c_K|\le C_\epsilon \rho^{D+1-\sigma-\epsilon}\;.
$$
At fixed $\rho$, $G_K\to 1$ and $c_K\to C_X^{\le D}$ by P. Inverting $G_K$ at late cutoffs proves both boundedness of $v_{D,K}$ and [equation (8) of the main note](OPE_YM4.md#4-deducing-the-ope-from-the-local-estimate). This order of proof uses only the norm of the matched mark at the join and the stepwise inverses above it in establishing (11). It avoids a separate exterior calibration for the auxiliary reading through $D+1$.

### Arbitrary accuracy with the original rates of P

There is a shorter argument if one only asks for an error $o(\rho^N)$ at fixed positive spectator distances for a given integer $N\ge0$. It isolates which parts of the proof are needed for asymptoticity. Keep the [moving-root exponent of P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2501) for each of the $m$ incoming point slots. By [the estimate at an arbitrary common grid](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2512) the unit in (5) can then be taken as
$$
 U_0=C\rho^{-\sigma-m/6}\;.
$$
Use Sections 3–4 in these units. They require a geometric allowance per earlier step, which these original moving-root bounds supply. Reference-divided loops have the same bounded cost at the join. Choose
$$
 D_0=\sigma+N+\lceil m/6\rceil\;.
$$
Apply P directly at $D_0$ with [its original pair of rates](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2014) $a_1=M^{-D_0-1/4}$ and $b_1=M^{D_0+1/8}$. The entire physical reading through $D_0$ is now matched. The backward sum of Section 5 converges since $a_1b_1=M^{-1/8}$. For the fixed cell in Section 6 the stop $j$ is fixed and $M^{-l}\asymp\rho$. The terminal unit is therefore bounded by
$$
 C U_0 a_1^l
 \le C'\rho^{N+1/4+\lceil m/6\rceil-m/6}
 \le C'\rho^{N+1/4}\;.
$$
The same bound holds after inverting the fixed witness matrix and for the resulting correlations at fixed margins. This proves accuracy $o(\rho^N)$ with the very same coefficients (6) of [the main note](OPE_YM4.md#3-one-coefficient-system-for-every-truncation) through $D_0$. It uses neither the refinement in Section 2 nor the extra physical row in Section 5. Those two steps give the sharper power for a **specified** truncation. The grouping and period estimates are needed in either argument.

## 7. Fixed Wilson spectators

If a fixed Wilson spectator fits in a cell separate from the shrinking pattern, its reflected bound follows directly by shortening with a positive margin. A single large contour can surround the point, so this argument alone is insufficient in general.

Here is the version for fixed native spectator contours and a fixed native expansion centre, all at positive distance from each other and the ordinary spectators, with the permitted levels of P. Translate the centre to zero and take a sufficiently fine **fixed** compatible end $j$ retaining that centre and all the fixed contour vertices. Take the observation period fixed first. Now keep the spectator slots open through $q$. Every term touching the shrinking pattern and a fixed spectator path at $q$ pays $e^{-c/h_q}$ by the separation in grid units, with constants depending on the fixed physical gap. To see this, apply [P, Section 19.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2574) with the scaled point slots of Section 2. Before grouping, a connected entry must reach the spectator from one of the selected constituents. The product and logarithm after grouping still retain such a connection. Closing the bounded number of cluster slots and attaching the bounded paths of Section 3 costs a constant. Summing over the choice of a distinguished spectator slot costs $O(1/h_q)$, leaving exponential decay. For many spectator slots the bound is the **incidence sum** of P before closure, with the cluster slots extracted by a finite coefficient operation. We do not enumerate all partitions of the spectator path at $q$.

Continue by P's mixed estimate to $j$ with one signed scalar difference and its unit $U a_1^l$. The earlier exponential absorbs the fixed geometric loss in (10). Pure spectator terms have their unchanged numerical divisions. The finite terminal integral now costs $C_{j,T,Y} U a_1^l$ for fixed $j,T,Y$. One may restore the original Wilson divisors by [P, Section 19.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2543). The exact calibration change of (8) of the main note costs at most its right side times a bounded mixed moment for each of finitely many polynomial labels. This proves (3) at fixed period. For the uniform large-volume statement enclose the pattern and all fixed spectators in one fixed larger cell, shorten the reflected array to twice its width, and repeat the fixed-volume estimate with sixteen signed clusters and their spectator copies. The root preserves the rate. This is the large-volume argument of [P, line 3415](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3415). Use the same common periodic subsequence as P for the mixed continuum data.

This argument provides no uniformity for an increasing number of spectator corners, a path approaching the small cluster on an uncontrolled scale, or fixed Wilson words intersecting the cluster. The statement for arbitrary moving point positions in the pattern uses the point estimates before the join. No continuous change of the native loop shape was used.
