# OPE when the points approach at different rates

This is a further argument for the [point expansion](OPE_YM4.md). It uses the regrouping of [the RG note](OPE_RG_FUSION.md) more than once. The geometric issue is that stopping at the smallest separation in a cluster and immediately joining all its members can require an unbounded path in the grid at that stop. Here the number of points is fixed, with no restriction on their relative separations. The [regrouping proof](OPE_REGROUPING.md) supplies the norm and period estimates used at the changes of variables.

## 1. Estimate to prove

Take distinct points $x_i$ within a distance $A\rho$ of the expansion centre $x$, with weights $d_i$ as before. Work in units $u=1$ and write
$$
 \delta_i=\min\left(\rho,\min_{k\ne i}|x_i-x_k|_\infty\right),
 \qquad W_\eta=\prod_i \delta_i^{-d_i-\eta}.
$$
Use $\delta_i=\rho$ for a singleton. Keep $x$ separate from the list unless it is an actual insertion. It need not be an extra point at positive distance from the others. For fixed $\epsilon>0$ the proposed bounds are
$$
 \begin{aligned}
 \limsup_K\mathfrak n_{K,T,b}(R_{D,K})&
     \le C W_\epsilon\,\rho^{-\epsilon}(\rho/b)^{D+1},\\
 |C_X^{d,\lambda}|&\le C W_\epsilon\,\rho^{d-\epsilon}.
 \end{aligned}
 \tag{1}
$$
Here $R_D$ is the same expansion and the **same measured coefficients** as for a one-scale cluster. There is no lower bound on $\delta_i/\rho$. Constants may depend on the number of points, their weights, $D$ and the fixed margins. We may add a fixed pattern of comparable-size loops at scale $\rho$ if all point-to-loop and loop-to-loop distances are at least $c\rho$ as in the main note. In the point-only case the extra loss $\rho^{-\epsilon}$ can be absorbed by adjusting the individual losses. An estimate in these units does not imply absolute smallness if an internal separation tends to zero faster than every power of the outer scale.

The cutoff limit is taken for fixed distinct positions. In particular, the number of steps between the innermost and outermost joins may be arbitrarily large, but is fixed before taking the cutoff upper limit. Uniform bounds throughout that interval are required.

## 2. A bounded propagation for a source that has already been joined

The elementary object in this argument is a bounded rooted scalar mark which has already paid for the singularities of its constituents. It can be propagated to a coarser grid without demanding any further inverse power of the mesh.

To see this use [P, Sections 18.1–18.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2432) at bound zero. The only physical coordinate is the constant. On positive ordinary degrees the argument on the curl quotient has no physical reading to subtract at this bound. Its spectral exclusion holds for every modulus above $M^{-1}$. The finite-word construction and [P, Lemma 7.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1022) then give, for some fixed length $k_0$, the analogue of P (7.5) with contraction on the complement of constants. One may equally use bound three, since it still has only the constant reading. We fix one such choice. At every step keep constants exactly, which is possible by factoring $1+z c$ outside the integration in P (5.1). The linear controls on positive degrees vanish on constants. The section can be taken to be the constant itself and is preserved by translations.

With $F=c\,1+e$ where $\pi e=0$, write the adjusted word map in these coordinates. Uniformly over the permitted rounding words,
$$
 \|e'\|\leq a_*\|e\|,\qquad |c'-c|\le C\|e\|,\qquad a_*<1 .
$$
The first estimate is the graph error bound of [P, line 1104](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1104) applied to the constant section. Thus even on an arbitrarily long sequence of words the full norm is bounded by $C'(|c|+\|e\|)$ by the geometric sum. Intermediate steps have a fixed cost, since $k_0$ is fixed. This estimate concerns the strong norm of a **single isolated adjusted source on the cover**. No boundedness of a product of microscopic fields at a common position is being assumed.

For a singleton which has not yet been grouped use instead the moving polynomial estimate (3)–(4) of the RG note at its own weight. One can use the same $k_0$ by choosing a sufficiently large word length for the finitely many input weights and the constant argument. Choose all preliminary thresholds and the outer grid fine enough for these choices.

## 3. Choice of successive grids

Let $q$ be the last joining grid of the main proof with $\rho/h_q$ between fixed large constants. Starting from there, take finer grids with meshes $h=h_q H^{-i}$, where $H=M^{k_0}$. We describe the integration in the direction of **increasing** mesh. Choose a fixed large threshold $B_0$. At a word boundary before the last, make the graph on the original points with edges
$$
 |x_i-x_j|_\infty\leq H B_0 h.
$$
Use its connected components for the partition after that boundary. Partitions coarsen as the mesh increases. At the finest such grids all points are singleton. At $q$ join everything to $x$, including any loops. Take $\rho/h_q$ sufficiently large compared with $B_0$ and the reciprocal point-to-loop margin.

The following facts keep the constants independent of the ratios of scales.

* Just before a change, distinct old components have all pair distances greater than $B_0 h$ by the rule at the previous boundary. During the intervening word the scale is no larger than the next boundary scale. Rounding errors are at most a fixed number of cells and can be absorbed by the choice of $B_0$. After a change a new component has diameter at most $(m-1)H B_0 h$ by a spanning tree, for $m$ original points. At $q$ use $2A\rho$ instead.
* For a singleton entering a nonsingleton component the first time, the mesh is comparable to its $\delta_i$. Indeed it has some incident edge at that threshold and had none at the preceding threshold. A singleton retained to $q$ has nearest distance at least $B_0 h_q$, up to the fixed constants. Thus (3) in the RG note costs at most $C\delta_i^{-d_i-\eta}$ at its first join. At earlier grids allow the fixed per-step growth in (4) of that note.
* Each new group takes one constituent position as representative and follows its rounded vertices until the next change. At a change first move the support paths to that representative without taking Taylor readings, as in the bottom-level construction of (6)–(7) in the RG note. Thus no translation on the bare tree coefficient norm at unchanged exponent is required. The path cost is bounded by a constant depending on $m,H,B_0$ and the fixed outer geometry. There are at most $m-1$ strict mergers before the last grouping with $x$.

At the microscopic end choose $K$ large enough at the fixed positions to finish all preliminary words before the first join. The choice of the graph uses the prescribed continuum points, so no ambiguity at a threshold requires a uniform modulus in $K$.

## 4. Control of the joint logarithm between merges

When a partition changes, take the entire selection of each merged group in the exponential and then take the logarithm in the new variables, as in [the RG note, Section 3](OPE_RG_FUSION.md#3-the-product-at-the-joining-grid). Leave all other groups and unclosed spectator slots unchanged. The isolated units of a new group may be taken to be
$$
 C_{\rm merge}\prod_{i\in\text{group}}\delta_i^{-d_i-\eta}.
 \tag{2}
$$
Here $C_{\rm merge}$ includes the preceding constants for the children. It pays the path costs and the finite sums over partitions. Increase it also to put the isolated input in the single-mark ball of Section 2 of this note throughout its subsequent evolution. Only finitely many such increases occur. They do not depend on the length of the intervals between changes.

We specify how the mixed bounds are used with moving, regrouped sources. Store each active isolated single with its own units. For an unjoined singleton these units may decrease towards the first join by a fixed geometric ratio at each preceding step. For a grouped source use the constant (2) throughout its lifetime. For each mixed entry divide by the product of the units of the labels it uses. At an ordinary step the change of units costs at most a fixed constant per point. The single histories follow Section 2 and the mixed logarithm satisfies the induction of [P, lines 792–811](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L792), with the actual separation of the current representatives. Over an interval with no change of partition the lower bound on the separation grows as the inverse mesh measured from its next boundary of merger. For components that survive that boundary the same lower bound follows by restricting to this interval. Thus the minimum lower bound is the chosen $B_0$ up to rounding. Pure spectator slots and mixed slots with an open interval are estimated by [P, Section 19.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2574). If all points have been grouped and there are no spectators left, only the single estimate and the period comparison are needed.

At the change itself the finite coefficient operation is bounded on the weakest stored norm. Products use the same exponent by submultiplicativity on unions and the mandatory weights multiply for disjoint failures. A block with a newly grouped variable can be made as small in normalised units as required by increasing $C_{\rm merge}$. Blocks involving none of the newly grouped variables are unchanged by restriction. For unclosed Wilson paths this assertion requires a count independent of the number of open slots at the change. To see it, regard the old logarithm as a polynomial in the point variables with coefficients in the open-slot and failure algebra. First factor out the exponential of its point-free part. The new point-free logarithm is unchanged. Every other factor of the old logarithm used in a selected coefficient now consumes at least one of the finitely many point labels. Hence there are at most $m$ factors in a product even when the open path has very many slots. Keep the slot variables themselves, without extracting an entire spectator word. Overlapping slots give zero. For disjoint slots the ordered joins are contractions in the projective norm of P, Section 19.2. The support weights are submultiplicative, but the short-set weight of I can incur a factor $M^2$ on the **output**. Charge this factor once to the regrouping constant. It is unnecessary in the weak mixed norm, which has no short-set weight. In the absolute incidence sum at a selected slot distinguish a factor containing it and sum all the others at their own point roots. There are at most $m$ choices, with no factor from the total path length. The same estimate at a point uses a factor bearing that point. Thus each regrouping is bounded for open spectators too.

Consequently the new mixed inputs fit the next step's ball without taking a new loss of exponent at each grouping. The next step once again has P's spare output exponent. The smallness threshold $B_0$ for the ordinary induction depends on the fixed per-step ratios and incidence, not on the total enlargement of units at a merge, which only decreases normalised costs.

For the discrepancy with the cover, fix the lifts in a box containing the entire outer pattern as in (8) of the RG note. The same recurrence for the normalised differences holds between changes, and at each change the finite selection map costs a fixed Lipschitz constant, with only finitely many changes. These statements also apply to differences caused by links to other reflected patterns. More explicitly each such link connects sets separated by at least $c b$ in physical units, so its initial gain is bounded by $\exp(-c'b/h)$ at the grid of creation. A connection retained through a change already has this path. A new connection in the grouped logarithm requires an old block between groups on opposite sides. The joining paths themselves stay within the respective patterns. The per-step geometric loss times these exponentials sums uniformly, as in (8) there. This proves that at $q$ a single grouped source costs at most $C W_\eta$, with the errors between copies or due to the period exponentially small in the outer separation or period in $q$ units.

The conditional integral identity is unchanged. At every step prior to a join the old active roots are separated, so same-step differentiated links miss those of all other corrections. After the join the new linear controls act on one source. Undo the latest correction first and then undo the algebraic groupings in the reverse order. The original product and scalar denominator are recovered also in the presence of other disjoint copies.

## 5. Applying the fixed-order estimate

Start the final comparison at $q$, now with units $C W_\eta$. [Sections 5–6 of the RG note](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d) use only these units at the join, the geometric allowance above it and the estimates on links between copies. In the exponent for the latter links one needs no power of the finest inverse distance. That cost was divided out in (2). The analogue of (11) there is
$$
 C(2+j)^C W_\eta (\rho/b)^{D+1-\zeta}.
$$
Pass to the measured coefficients by the same fixed exterior system, use $0<\eta<\epsilon$ and $0<\zeta<\epsilon$, and absorb the fixed log losses in the remaining power. This gives (1). The estimate for the identity coefficient uses the raw grouped bound at $q$. Higher coefficients use the annihilation of all lower weights by the witness of the indicated grade.

The [rate comparison](OPE_REGROUPING.md#3-which-rates-are-used-after-a-change) keeps pure point entries and point–path entries in separate norms through all scalar mergers. Only closing a cycle can turn a term with path slots into a new pure scalar. This separates the bounds for repeated scalar grouping from the fixed extra rate needed at that closure. A bound just for a single fixed terminal expectation would not suffice. The argument does not treat a small point-to-contour distance relative to the diameter of that contour, where one would have to retain and renormalise observables on the line.
