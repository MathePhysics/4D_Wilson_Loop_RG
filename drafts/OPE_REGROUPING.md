# Regrouping scalar marks in the presence of open Wilson paths

We need a uniform estimate on the **change of source variables**, as well as on the integration step on either side of it. There is a small trap here. The projective norm of a product of disjoint runs is submultiplicative. The extra weight $M^{2h(D)}$ in [I, lines 3240–3253](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3240) is not. Two nonadjacent singletons have weight one each and their union has weight $M^2$. We account for this below.

Use [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex), Sections 5, 7, 18 and 19, and [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex), Parts M and U. The steps below are intended to fill in the argument behind [the single-scale estimate](OPE_RG_FUSION.md#4-comparison-with-the-cover-before-and-after-the-join) and [the multiscale estimate](OPE_MULTISCALE.md#4-control-of-the-joint-logarithm-between-merges). The proof uses the local absolute bounds in those sources, including the bounds before projection. A bound merely on the expectation of an already closed list would be insufficient.

## 1. One change of variables

At a fixed grid keep the square-zero variables $u_p$ for failure labels, the open slot algebra of I, and the commuting square-zero variables $z_i$ for at most $m$ scalar labels. The integer $m$ is fixed. The number of open slots outside the pattern can grow without bound. Write the logarithm as
$$
 A+\sum_{\varnothing\ne J\subseteq I_0} z_J H_J,\qquad
 H_J=\sum_{D,F} \sigma_D u_F H_{J,D,F}.
$$
Here $I_0$ denotes the scalar index set, $D$ an open-slot set and $F$ a failure set. Each coefficient can itself be a sum of records. $A$ contains **all** coefficients without scalar labels, including the unmarked logarithm and the pure Wilson calculation. The extensive scalar density outside this formula is kept unchanged. The algebraic identity for a product of runs uses the order on each cycle. Under a change of frame a run has the two endpoint actions. At every internal join they cancel, and on closing a cycle the normalised trace is invariant. The norms used in the open calculation are invariant under these unitary endpoint actions. The scalar labels and all completely selected insertions are gauge invariant.

Let the scalar labels be partitioned into groups $G_a$. An untouched label is a group of one. Define the linear operation $\mathcal S$ which deletes a monomial if any group is only partially selected, and replaces each full $z_{G_a}$ by a new square-zero variable $w_a$. It leaves all failure and open variables in place. For a nonempty set $J'$ of new variables put $L=\bigcup_{a\in J'}G_a$. Then
$$
 \begin{aligned}
 \mathcal S\exp\left(A+\sum_{J\ne\varnothing}z_J H_J\right)
   &=\exp\left(A+\sum_{J'\ne\varnothing}w_{J'} H'_{J'}\right),\\
 H'_{J'}&=\sum_{\substack{\pi\in {\rm Part}(L)\\
             \pi\vee \{G_a:a\in J'\}=\{L\}}}
                      \prod_{J\in\pi}H_J .
 \end{aligned}
 \tag{1}
$$
The join of the two partitions is their common coarsening obtained by taking connected components. Factor out $\exp A$ first. In the coefficient of a complete selection every partition $\pi$ occurs once, because the ordering factorial cancels the exponential factorial. Its components relative to the prescribed groups give a unique partition of $J'$. Summing over that partition proves (1) by exponentiation. This works over the full coefficient algebra, even with zero divisors. In particular one never divides by the unmarked coefficient of the actual failure set. Extraction of the actual failure set commutes with $\mathcal S$ by linearity. One must do the multiplication in (1) **before** that extraction.

For an arbitrary sequence of changes on the same grid, the operations on the exponential compose to the corresponding coarser selection. This follows by testing each monomial. It includes the empty selection. It does not assert equality of the RG histories associated with choices of different joining grids.

### Closing local cycles without closing the spectators

For a bounded collection of cycles to be closed at the present grid, take their interval labels as additional members of $I_0$ for this operation only. Their total number is bounded by the template and the chosen joining scale. Group all intervals of each selected cycle together, with any point labels in the same group if desired. In factoring out $\exp A$, $A$ now means the entire part free of these selected intervals and points. In the products in (1) contract all selected runs in the given order. Each group containing a cycle takes its complete trace. The operators remaining on the unclosed spectator runs are exactly the coefficients of their open algebra. The proof of (1) applies since different connected components use disjoint completed cycles and the failure and spectator products are associative and commutative with the ordered joining convention. The numerical multiplier of each closed cycle is inserted once when its group is present. It is bounded in the individual auxiliary units by [P, lines 825–833](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L825) and [3207–3214](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3207). The pure spectator divisors are unchanged. No summation over partitions of the spectator path has been performed.

## 2. Norm of the regrouping

Use a common weak support exponent $k$, chart radius $r$ and stored log price $\lambda X$ per failure, as specified in Section 3 below. Include all determination sites, old roots and endpoints in the support $A_p$ of a record $p$. Write $b_p$ for the supremum on its recorded charts, with the projective norm on its run tensor. Divide its coefficient by $\prod_{i\in J}s_i$ for positive scalar units $s_i$. For an auxiliary cycle slot in the preceding paragraph take unit one. The local scalar sums of interest are
$$
 B_J=\sum_{p:\,J(p)=J}
 e^{k|A_p|+\lambda X|F_p|}\,b_p\Big/\prod_{i\in J}s_i .
 \tag{2}
$$
The sum includes all spectator slot sets. For $J\ne\varnothing$ it is bounded by incidence at any specified label of $J$, or at its designated owner, since every record contains that owner. For an auxiliary interval use the old slot bound (A1) including the mandatory part. Thus in (2) one has a **sum** over the entire rooted family, rather than a bound on each fixed spectator selection. Reversing these quantifiers would introduce a dependence on the length of the spectator. No such statement is used for $J=\varnothing$.

For every group choose a connected set of paths from its old labels to its new root, of total size $l_a$ in grid units. For a closing cycle include the cycle itself. Keep these paths, even for the constant coefficient. The following bound holds for a fixed $J'$:
$$
 B'_{J'}\leq C_{\rm run}\,
  \frac{\exp(k\sum_{a\in J'}l_a)\prod_{i\in L}s_i}
       {\prod_{a\in J'}s'_a}
   \sum_{\pi\ {\rm in}\ (1)}\prod_{J\in\pi}B_J .
 \tag{3}
$$
Here $l_a=0$ for unchanged labels and $C_{\rm run}$ includes numerical multipliers of a bounded collection of closing cycles. We may take the extra run factor in $C_{\rm run}$ to be one for the weak norm (2), or $M^2$ if the **result** is measured with the ordinary short-set weight of I. In the latter case charge it once to the result of the entire product, since $0\leq h(D)\leq1$. There is no product of such losses along the edges of a long loop. For unchanged coefficients keep their old bounds exactly.

To prove (3), work first with one term of a connected partition. Its union with the chosen paths is connected, by the incidence condition in (1). The support weight of this union is bounded by the product of the input weights times the indicated path cost. A nonzero product uses disjoint failures, so its failure price is the product of the old prices. If the same physical link occurs more than once, use a single variable for all occurrences and the union of the frozen masks. The local supremum of the product on this chart is at most the product of the suprema, using [I, line 3369](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3369). The only added data are fixed paths. No condition on their holonomy and no new frozen neighbourhood are needed. Complete the sums at the specified old roots using (2). A product at incidence of a specified spectator slot is bounded by the same total. Equivalently distinguish the factor containing the slot, with at most $|L|$ choices, and sum the other factors at their scalar roots. This proves (3). In particular one need not pay for a second copy of $\exp A$.

For two input families in a ball $B_J,\widetilde B_J\le B$ the same estimate holds for differences with the partition sum replaced by
$$
 \sum_{\pi\ {\rm in}\ (1)}\sum_{J\in\pi}
       B_+^{|\pi|-1}\|\Delta H_J\|,\qquad B_+=\max(1,B).
 \tag{4}
$$
Use the product telescope, with the same paths in both terms. A difference of numerical factors contributes its own absolute difference times the bound for the undivided product. For real or complex linear alternatives use the sum of their absolute coefficients. The number of alternatives, unlike the number of open intervals away from the change, must be fixed.

For instance, when the normalised input totals are bounded by one, let $m_*$ bound the scalar and locally closing labels. Keep $s'_a=s_i$ for unchanged labels. For the others take
$$
 s'_a=K_* e^{k l_a}\prod_{i\in G_a}s_i .
 \tag{5}
$$
Every changed coefficient has at least one factor $K_*^{-1}$ in (3) and (4). The number of partitions is at most $m_*^{m_*}$ and the number of new subsets at most $2^{m_*}$. One can therefore choose $K_*$ so the sum of all changed entries, including their mixed incidence, is below any specified positive radius. The same formula with an additional fixed factor handles any fixed input bound $B$. Only a bounded number of strict regroupings occur. For each one $l_a$ is bounded by the merge geometry. This is the reason for joining at the first comparable mesh rather than at the smallest distance in a configuration with many scales.

### The invariant required for a new single

When a new coefficient has just one scalar label and no remaining spectator slots, its empty-failure total on a passing periodic grid is the selected density divided by the unmarked passing density. This follows directly from (1) with the other variables zero. The actual adjusted density is gauge invariant and independent of the chart anchors. The unmarked body is positive. At nonempty failure sets we keep the full logarithmic coefficient from (1), without taking ratios. On lifting the passing identity to the cover the discrepancy tends to zero by Section 4. Consequently the new ordinary total can be placed on the **bottom level** of the single-mark ladder, with zero on the other levels. Each level then has the weak identity required by [P, lines 690 and 1020–1029](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L690). The mandatory part is already at the same bottom rate. One does not need Taylor cancellation on the new single or any estimate of its separate Taylor grades at the change. The full unscaled norm bounds every fixed reading on a smaller exponent as in [P, lines 679–687](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L679).

## 3. Which rates are used after a change?

We separate two operations. A scalar grouping changes only the point variables while leaving **all** open slots untouched. The closure at the last joining grid takes the complete selection of the bounded local cycles as well. These operations need different estimates.

### Scalar groups

Use $k_s,r_s$ for the weakest exponent and radius in the pure point ladder of [P, lines 624–631](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L624), and $k_m,r_m$ for the weaker mixed rate of [P, line 2587](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2587). Use $r_m\leq r_s$ and $k_m< k_s$, also below the corresponding pure open bounds. By a mixed entry here we mean one with at least one scalar label and one path slot. Failure labels are allowed in every class. Use the stored failure price common to the incoming rows, decreasing to the smaller one if necessary at the start. The old labels are consumed and the outgoing price is supplied afresh by the current step, as in [I, line 3099](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3099).

Projecting the open variables to zero commutes with (1) for a scalar grouping. Thus a new pure point entry is built **only** from old pure point entries, even when the physical computation also contains long open paths. The single and multiple scalar rows of P, Section 5.4 have a common bottom rate $k_s,r_s$. Use (3) at that rate, restricting higher rungs to their bottom chart, and put each new isolated single into the bottom point rung. A mixed output uses (3) at $k_m,r_m$ and stays mixed. Pure open entries are unchanged. These statements hold also at reduced exponents for differences, using (4). There is no sequence $k_s\to k_m\to\cdots$ as successively closer point groups are combined.

In particular one must not restart an isolated scalar from a mixed coefficient at the scalar rate $k_s$. The separation into these two classes prevents just that operation. The subsequent scalar integration is the original one, including the unmarked scalar law. The compactness estimate for a single in [P, Lemma 7.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1022) permits initial data at the bottom level. During a long interval without another merger the moving-root argument at weight bound zero in [the multiscale note](OPE_MULTISCALE.md#2-a-bounded-propagation-for-a-source-that-has-already-been-joined) controls the isolated source. At a merger only the bottom norm and the weak identity are used.

### Closing the local cycles once

At this change a new pure point entry can contain the old mixed entries, since their path slots have now been consumed. Choose a second scalar bottom pair $k_c,r_c$ below the pre-closure mixed rate and the pure open and scalar rates. Allow enough room to keep a further reduced rate for (4). The new group, including paths to its root, is put at this pair by (3). If open exterior paths are present, use a still weaker pair for the remaining mixed entries. There is only **one** such closure in the geometry here. This is not an iteration over indefinitely many sizes of loop.

The existence of these simultaneous choices follows from the fixed-multiplier construction of [I, lines 3104–3114](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3104), [3281–3290](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3281) and [P, lines 831–833](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L831). To spell out the order, take a finite ratio between adjacent weak exponents large enough for the losses of P and I. Place their maximum inside the allowed raw output rates, with the smallest one still a fixed fraction of this maximum. Take the decision threshold and weak radii sufficiently small relative to that smallest rate. The cost divided by the input exponent for changing to any prescribed multiple in the support part of the deterministic substitution is $O((1+\log M)^8/M)$ with a fixed multiplier. The other two losses in I, line 3108, are made small first at large $M$ and then large strength. The top pair and the scalar history are common. The different lower parts of the scalar ladders are used for estimates and linear controls. They neither change the kernels nor introduce a new coupling after the closure. One may fix the scalar ladder needed after closure first and reserve stronger rates for the incoming mixed calculation. This requires only the indicated finite choice before fixing the common $M$.

In the comparison after closure the *polynomial section* used to match the end reading has its own history at $k_c,r_c$ already above the joining grid. A selection in another cell can be of this type at the same time as the full point and loop pattern. For this reason use the common weakest mixed rate for **connections to another cell**, including connections involving this polynomial. One way to avoid any bookkeeping ambiguity is to apply the scalar-group argument with the following restrictions by deletion of variables.

* Inside the old pattern alone use the stronger pre-closure rates just described.
* Inside a cell carrying the alternative polynomial alone use its own scalar ladder.
* An entry involving distinct cells, or the spectator path as well as a point, can be kept at the common weaker rates. If a local pattern has an internal mixed row, keep its stronger bound as well by restriction to the local pattern.

For a cross entry involving distinct cells **without** any exterior path slot left after closure, reserve a discrepancy exponent at or below the pre-closure rate of that cross entry. Such coefficients between cells use only the weak discrepancy estimate of [P, lines 792–811](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L792). They never enter a new isolated single. In general the reason one can retain different bounds on different restrictions is the triangular identity
$$
 \left.\log Z\right|_{\xi=0}=\log\left(Z|_{\xi=0}\right)
$$
for deletion of any family of source or interval variables in the normalised formal exponential. At a packing step delete **whole** unselected bins, including their preimages. The numerical one-bin and adjacent-pair factors respect that operation by [I, line 3327](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327). The identity need not hold for selecting a nonzero component of a bin.

## 4. The bound for a whole pattern on a period

It suffices to compare a restriction containing all the local constituents of one pattern. Deleting the other cycles and scalar labels commutes with the operations defining this restriction. The connected entries **within** the pattern must remain. If the pattern consists of a point and one loop, the two individual period estimates alone miss precisely their connected entry.

### Local comparison through one integration

Use the [period comparison for the whole restricted diagram](OPE_PERIOD_COMPARISON.md). Write the quotient logarithm as the actual unmarked one plus the projected cover insertion list plus a weak error $v$. For the output period $\ell$ in output cells, let $E,E_{\rm out}$ be the normalised weak incidence sizes of this error before and after one step. The estimate is
$$
 E_{\rm out}\le C E+C e^{-c\ell}.
 \tag{6}
$$
The period must be large compared with the lifted pattern and the fixed preparation radii. The geometry and group of active labels are held fixed through this step, with the prescribed change from old interval slots to new bins. A bounded ratio of point units is included in $C$.

We use the numerical controls and assignments computed on the cover on the projected lists. A change of ordinary representative equal to the sum of its assignments on the actual failed plaquettes is compensated exactly on every selected coefficient by [the substitution (5)](OPE_PERIOD_COMPARISON.md#2-freezing-a-change-of-representatives). Thus no part of the weak error is used to choose a new representative. The raw comparison is [estimate (7)](OPE_PERIOD_COMPARISON.md#3-raw-integration-with-a-weak-error). Use the cover divisions on the complete selections of the restricted paths. In the two packing sums give each point variable a fixed small weight $\tau$, costing at most $\tau^{-m}$ on extraction. The projected reference then leaves room for a further weak perturbation, [estimates (9)–(10)](OPE_PERIOD_COMPARISON.md#4-the-packing-operation-with-prescribed-factors). This yields (6) without differentiating the top-level centred path map in directions that do not satisfy its jet identities.

### Iteration and resetting the discrepancy norm

Let $N$ be the period at the final join in joining-grid units. The incoming polynomials agree at the microscopic cutoff. At $i$ steps above the join, $\ell_i\asymp M^i N$. The fixed number of applications of (4) at changes of variables contributes only a fixed multiplier. Consequently
$$
 E_{\rm final}\le C_*\sum_{i\ge0} C_0^{i+1}e^{-c M^i N}
                   \le C'e^{-c'N}.
 \tag{7}
$$
The same inequality starting at each intermediate period proves smallness for the next step by induction, once the minimum period is large enough. At a merger define the isolated single by (1) on the cover and keep the difference from its projection as the additional weak coefficient. Its input is only to the crude raw estimate at the next step. The cover single alone enters the high-level Taylor estimates. At closure restore the individual physical scalars once by [Section 5 of the comparison](OPE_PERIOD_COMPARISON.md#5-iteration-and-physical-normalisation).

## 5. Distinct groups, period copies and spectator paths

When the current representatives are separated by at least $D_*$ in output units, every logarithmic entry meeting two different scalar roots contains a path of that length up to the fixed owner errors. The same is true of an entry meeting a scalar root and a path slot at this distance. The enlarged output exponent of [the simultaneous comparison](OPE_PERIOD_COMPARISON.md#6-adding-other-cells-and-a-long-spectator) therefore bounds the mixed entries in stored units by
$$
 C \tau^{-m} R_0^m e^{-cD_*}
 \tag{8}
$$
where $R_0$ bounds the per-step ratio of scalar units. This is an estimate rederived at **each** integration, including on entries that were mixed on input. It uses connected support, which is retained even on the deterministic substitution. The per-step bound need not be iterated by multiplying by $C\tau^{-m}$ without the exponential. Choose $\tau$ once for the normalised input ball. Choose $D_*$ large enough for (8) after rounding. This choice is independent of the path cost at the merge, paid separately by (5). The fixed number of initial exceptional steps can instead use their finite common constants.

For per-bin incidence on the unaffected open path we use (8) only on **mixed** entries. The pure open map has the original contraction of I. When a pattern is grouped at the last grid, a mixed entry in the new logarithm must contain an old connection to that path by (1). Every other factor in the same product contains a label of the local pattern and has a bounded rooted sum in its units. Thus the small factor survives in the new mixed norm, by the proof of (3). The same argument applies to the norm of an entry joining two different reflected copies. If their separation at the final join is $H$ one gets $C e^{-cH}$ after restoring the physical units of the groups. Enlarging the constants for the finite number of changes and decreasing the exponent allows the bound even with several components at one change. For example a fixed pattern joined on a shortened array of side $2b$ has $H\gtrsim b/h_q$. Its inter-copy error is $C\exp(-c b/h_q)$ before changing to the units of the OPE difference. The last estimate uses neither a sum over the whole spectator path nor a separation from that path in *physical* units bounded below independently of the scale.

Here is the same conclusion written for the actual signed test of [the OPE proof](OPE_RG_FUSION.md#6-testing-the-difference-in-a-cell). Let $U$ be an upper bound on the single-pattern units at $q$, as in (5) of that proof or the multiscale replacement. Let $l$ be the number of elementary steps from $q$ to the actual cell stop $j$. Before closure, in each cell choose the input pattern or the matched polynomial. They use the same unmarked density. No mixed product of two alternatives in one cell is used. In the exponential take the signed sum of the two complete selections and leave the empty selection unchanged. In the new logarithm the single is the difference of singles. A coefficient touching several cells is multilinear in those selections by the moment–cumulant formula, since each cell occurs in just one factor of any partition. Its pre-existing error at the join, for a touched cell set $J$, is therefore at most
$$
 C U^{|J|} e^{-c B_1 M^l}\;.
$$
For one cell this statement is for its quotient discrepancy. Its cover difference is dealt with by the separate zero end reading. The bound for $|J|\ge2$ refers to the whole inter-cell coefficient. The path bound just proved applies also to a touched spectator. Qualitatively small errors on individual marks would be insufficient here.

The end unit is $t=U a_1^l$, and at the join the signed unit is $R^l t$ with $R\ge a_1^{-1}$. Consequently $U/(R^l t)\le1$. In these units the last error is at most $C e^{-cB_1 M^l}$, even before using the allowance for earlier depths. Propagate the single discrepancy for at most $l$ steps. The contribution at the stop is bounded by
$$
 C C_0^l e^{-c B_1 M^l}
       +C\sum_{i=0}^{l-1} C_0^i e^{-c B_1 M^i}
       \le C' e^{-c'B_1}.
 \tag{9}
$$
Inter-cell coefficients use (8) at each subsequent step. For $l=0$ the empty sum disappears and the first term already has the desired size. The factors growing with the length of the fine history *before* $q$ were paid at the individual units in (7). They never multiply the entire interval from the microscopic cutoff to the comparison end $f$ in (9).

Finally all regroupings preserve the physical coefficient extraction. A latest divergence adjustment at a scalar step is integrated at fixed previous field and seeds with the normalised chord law of [P, lines 988–1002](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L988). Other adjustments at that step read disjoint differentiated links. Older sources are fixed. After removal of later adjustments, undo (1) by retaining its original complete selections, still at the same microscopic denominator. This order also applies when one cell has a polynomial alternative and another a pattern. The final estimate is for the signed physical integral with all reflected copies. There is no estimate on the expectation of the absolute value of the raw difference.

## 6. Scope of this step

Under the coefficient estimates of P and I, (1)–(5) give the bounded change and the single-mark input. Equations (6)–(9) give the two error estimates needed at and after the join. The same bounds permit a finite sequence of scalar changes before closing the local cycles. No change in the original Wilson action or renormalisation of the individual fields was made.

The part most worth a further proof check is the weak comparison (6) with both a scalar mark and open slots. The [separate comparison](OPE_PERIOD_COMPARISON.md) keeps the cover assignments fixed and uses only the raw differential on the additional list and the packing bound for that weak list. The exact weak identity is needed on the cover before choosing the assignments. All ordinary signed choices, all exterior readings, and the terminal projection estimate from the main notes are separate steps. There is no bound uniform in the number of slots one elects to close at a single change.
