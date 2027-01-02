# The open iteration at an isolated intersection

This note works through the modification of [I, Section U.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3220) needed for [the proposed graph OPE](OPE_INTERSECTIONS.md). The proof in I states hypotheses on separated curves. We use its estimates on individual intervals, scalar backgrounds, and the absolute series, and give the changes in the argument where the incidence of the intervals enters. In particular we cannot simply apply Proposition M.6 to a figure eight.

## 1. Geometry and the product on open runs

Work on the native straight grids of [P, Section 4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L334). Subdivide each coordinate segment into single terminal bonds and then into straight children at every preceding grid. All vertices are retained. The physical spacings are $h_j=L^{-j}$ in units $u=1$. The straight ratio is $M=L^n$, with the exceptional combined initial ratio in P. Fix the representation list, including duals, before choosing the common block. We may need a larger $M$ for the estimates here than for a chosen family of simple loops. No change of bare coupling or scalar law is involved.

Take the geometry of [Section 2 of the graph note](OPE_INTERSECTIONS.md#2-the-geometric-restriction). Keep the true vertices open and join at ordinary subdivision sites. In particular a run traversing an entire lobe still has two tensor indices at the vertex. Products on disjoint slot sets multiply matrices in the order of their runs and tensor different runs. Completion means a trace only on a component with no branching vertex. The projective norm of the operator norms is submultiplicative, since this holds on elementary tensors and we can take the infimum over decompositions. No tensor of growing valence is attached to a run. At a branch the two ends of a path based there carry independent indices with the same site gauge. Repeated physical link arguments use one field.

Write $h(D)=0$ for a singleton or a subset of the intervals incident at one site and $h(D)=1$ otherwise. This use of $h$ for slot sets is distinct from the mesh $h_j$. Write $\pi D$ for the new bins touched. For an old record with connected determining set of size $l$ we have on ordinary steps
$$
 |D|\le C l\;,\qquad |\pi D|\le C(1+l/M)\;,\qquad
 h(\pi D)=1\ \Longrightarrow\ l\ge cM\;.
 \tag{1}
$$
For the first estimate use the bounded number of intervals through a site. For the second traverse a spanning tree in both directions and cut the walk into pieces of length at most $M$. Each piece lies in a bounded number of coarse lattice cubes, each with a bounded number of coordinate edges. For the last estimate, pairwise incident distinct unit edges of a cubical lattice have a common vertex. Otherwise three of them make a triangle. Take the periods larger than four units. Two nonincident closed unit edges are at least one unit apart in the maximum norm, also on the repeated lattice. Thus if the coarse set is not short, the determining support joins two sets separated by $M-O(1)$ old units. There is no such bound for adjacency defined by the order in a self-intersecting traversal.

The estimates before division use only bounded multiplicity, the absolute sums for an occurrence through a selected slot, and contractivity of the product. Specifically, in [I, lines 2090–2106](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2090) distinguish any one interval of a marked occurrence. The choices in the displacement sum at [lines 3015–3017](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3015) are still distinct abstract labels in each nonzero product. At a shared vertex multiplicity is at most eight times the per-interval bound. Hence the row sum and contact count change by a fixed factor. Keeping the colour slots uncontracted removes the use of a trace at the end of a lobe. It does not alter the scalar Gaussian or the chart on a physical bond. The local real section and the endpoint changes of [I, lines 2430–2438](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2430) act on each open end, even if two ends have the same physical location. The endpoint connectors are empty on the retained axes. The exceptional initial step uses only the bare words, with the finite change of interval lengths in [P, lines 2547–2551](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2547).

## 2. Preparing the short terms

Use the level norms of [I, lines 3249–3255](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3249) with this $h$. On ordinary terms the slot sum at each level $i$ is
$$
 N_i(H)=\sup_e\sum_{p:e\in D_p} M^{2h(D_p)} e^{k_i|A_p|} b_p\;.
$$
Here $A_p$ is the entire determining set and $b_p$ uses the projective norm of the run tensors on the level charts. The lowest norm also includes the old mixed incidence sum with its failure price. Keep the same extra linear and quadratic bounds at the highest level. As in I, separate a bare singleton and its top correction at each interval.

Apply the termwise Haar projection to regular records with the inverse endpoint actions. At $v$ use **one** Haar variable for every occurrence of that site. The norm is at most one, by unitary invariance on each factor. The total is unchanged on passing data by joint endpoint covariance. Convolve distinct anchors once and add the first derivative in the displacement as in [I, lines 3258–3264](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3258). At the trivial field the auxiliary derivative of each prepared record vanishes.

For an ordinary short run use the scalar subtraction of I. For a short set $S$ of distinct rays at a branching site let $C_p=H_p(1,1)$. This is an intertwiner. Subtract the record $C_p U^{\rm bare}_S$, with $U^{\rm bare}_S$ the tensor of the outward bare interval matrices. This change sums to zero at fixed $S$, since at identity all the divided moments on the star are one and their cumulants of size greater than one vanish. In the deterministic telescope this applies to each difference of two divided outputs. For a singleton the value of the bare path is first removed. Only the deterministic increments undergo this preparation. As in I, a small term entering at the lowest level need not yet satisfy a jet condition.

The multiplication at the vertex is bounded in the projective norm by the product of the norms. Indeed $\bigotimes_{h\in S}\operatorname{End}V_h$ with the projective norm is a unital Banach algebra. An incoming leg can be transposed on reversal, an isometry on the operator norm. The constant tensor is inserted at its own vertex before joining the outer ends. There are at most eight bare intervals attached to the support and the highest-level cost is bounded independently of $M$. Because $C_p$ commutes with the diagonal group action, this correction is covariant on the whole star. At identity its derivative along a site gauge is the same as that of the original term. Thus for every prepared short correction
$$
 H_p(1,1)=0\;,\qquad D_\xi H_p(1,1)=0\;,\qquad D_V H_p(1,1)[d\phi]=0\;.
 \tag{2}
$$
This uses one value of the site potential at a common vertex. Independent gauge variables on its separate visits would give the wrong assertion.

On a connected patch of size $l\le c_1M$ use the common smooth frame of [I, lines 3292–3301](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3292). The physical logs and truncated anchor logs cost $Ct_j/M$ and the variation from directional constants costs $C(1+l)t_j/M^2$. The constants are the differential of a single affine potential on the lifted patch. Equation (2) therefore bounds a short term by $C b_p((1+l)t_j+t_j^2)/M^2$. The endpoint changes cost at most $\exp(C t_j|D_p|)$ as in I. For $l>c_1M$ a fraction of the highest exponent pays $M^2/t_j$. On the larger free discs, polarisation, the leading neighbourhood and the endpoint changes then give the bound
$$
 C_* b_p e^{3 k_* l/4}
 \begin{cases}
 t_j M^{-2},& h(D_p)=0\;,\\
 1,& h(D_p)=1\;.
 \end{cases}
 \tag{3}
$$
Here $C_*$ is independent of large $M$. The lower-level estimate [I, lines 3283–3290](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3283) uses $|D_p|\le Cl$ and receives just the new fixed multiplicity. The smooth frame estimate concerns the common lift of fields on the patch. It never uses a choice of how the rays are to be paired at $v$.

## 3. The two sums over bins

Use the original reference filling on each bin. Its old children lie on a single coordinate edge. Omitting $a$ children leaves at most $1+a$ runs, with the same bound as in [I, lines 3305–3314](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3305). To each perturbing entry with slots $D$ charge $\exp(Ck_j|\pi D|+Ct_j|D|)$. Equation (1) pays the first cost. The second is paid as in [I, line 3323](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3323) using the raw slot weight or the old exponent as appropriate. The first sum joins perturbing entries sharing a bin. If the incidence at a bin with the extra weight $e^{a_0|G|}$ on the connected output support $G$ is at most $\eta$, an entry touching $p\le C|G|$ bins pays $\exp(pL)$ for its children. Hence the rooted tree sum stays at most $2\eta$ when $2C\eta<a_0$. The first components $Q_Y$ obtained by filling the gaps are consequently $O_M(\eta)$ at a specified bin in the enlarged output norm.

For the subset $S$ at a vertex there are at most eight bins in the identity measurement in [equation (3) of the graph note](OPE_INTERSECTIONS.md#4-an-exact-normalisation-on-the-whole-star). A term differing from the singleton reference must use at least one $Q_Y$ or one numerical singleton correction. The number of partitions of $S$ is bounded. Thus with the same spare exponent for joining the finitely many incident intervals,
$$
 \|F_{v,S}-1\|_{\rm proj}\le C_M\eta\;.
$$
The estimate holds for the absolute sums of records, retaining supports after numerical evaluation. To multiply records of the identity series, attach the star to each nonconstant factor, a fixed cost. For $C_M\eta<1/2$ the Neumann series gives absolute sums for $R_{v,S}-1$ bounded by $2C_M\eta$, enlarging $C_M$ as necessary before imposing smallness. On an ambient coefficient ball project the numerical identity value onto the commutant by Haar averaging before inversion, the matrix version of extending the normalised trace. This is a fixed linear norm contraction and agrees on the covariant subspace.

For $|S|\ge2$ the constant parts cancel in the partition formula for $\Gamma_{v,S}$. The incident sum of all these corrections at any bin, with support retained, is $O_M(\eta)$ because the valence is bounded. In the second sum use the scalar adjacent corrections at ordinary sites and the disjoint hyperedges of [equation (4) of the graph note](OPE_INTERSECTIONS.md#connected-corrections-without-assuming-that-matrices-commute) at the branching sites. Each new hyperedge needs at most eight singleton backgrounds at unfilled endpoints. A used endpoint is filled exactly once, including if it also meets an ordinary adjacency. Scalar factors commute with the tensor actions. Multiplication and gluing are bounded by expanding the intertwiners into elementary tensors and then taking the infimum over decompositions. The output support of a hyperedge is connected through the common site. For sufficiently small $\eta$ the same tree bound applies a second time after increasing the fixed constants. Components on disjoint bin sets factor exactly, including when they use disjoint subsets at one vertex. This last assertion needs the partition formula for $\Gamma$, not just a subset expansion of $R-1$.

The estimates work on a slightly larger ball, so first and second coefficient derivatives are bounded by directional Cauchy before taking incidence suprema. The same proof with fixed cover matrices gives the weak perturbation estimate of [the OPE paper, Lemma 2.5](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L402). For this estimate no inversion is varied. With scalar point labels use a fixed small weight $\tau$ per point before taking the two sums and pay at most $\tau^{-m}$ on extraction.

## 4. The derivative, the two changes and iteration

At the prepared singleton reference the derivative is [the exact formula (5)](OPE_INTERSECTIONS.md#connected-corrections-without-assuming-that-matrices-commute). For an old direction supported on $D$ the only new set is $Y=\pi D$. The subtracted term is bounded by the same estimate as the first one since evaluation at the identity costs one and the number of backgrounds is bounded by the maximum valence. Before filling use (3). After division by the input weight the derivative in the highest norm costs at most
$$
 C_* M\, M^{2h(Y)-2h(D)-2(1-h(D))}e^{-c l}\;.
 \tag{4}
$$
The first $M$ counts old slots at the specified bin. If $Y$ is short this is $O(M^{-1})$. Otherwise (1) supplies $l\ge c'M$, so $CM e^{-c l}=O(M^{-1})$ after retaining a smaller support exponent. The crossing would have invalidated precisely this estimate in the original order along the word. As for [I, lines 3335–3339](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3335), choose $M$ first for the strict contraction on the singleton ball, then a small perturbation ball using the second derivative at this fixed $M$. The singleton reference uses no change at a true vertex other than the one-bin scalar division. Its size estimate $C_2+C_3 B_s/M$ is unchanged.

For the first change (before packing), the raw and desired deterministic readings still agree as totals on passing fields, with all endpoints retained. For the second, the null change is the preparation of Section 2 at each fixed slot set. It is a null change because both the product and the vertex inverse use the summed values. For a folded difference at fixed slot set keep the incident endpoints in the support and apply [I, lines 3344–3367](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3344) in the open tensor algebra. In particular at the actual set $F$ of failures an ordinary change $\sum_{p\in F}G_p$ is compensated by multiplying every nonempty coefficient on $I'$ by $\exp(-\sum_{p\in I'}G_p)$. The cancellation is in the algebra of **disjoint interval selections**, where the product is commutative. It is not a cancellation of exponentials of arbitrary noncommuting endomorphisms on one colour space. The matrix action at the selection of bins lies between the two changes. It is linear on each selected product and commutes with taking the coefficient of the failure set.

The two incidence bounds for attachments, the switch price and the contraction of masks are unchanged. In particular the cost for the new lowest-level residual and its variation remains bounded by
$$
 \epsilon_0=C_M(X^{-1/8}+e^{-c_M R})+C_{M,R}e^{-c_M X}
$$
with the positive power reduced if necessary for the chord modification of P. Here $R$ is the fixed folding radius and $X$ the minimum strength. The first constant is independent of $R$. The inversion of the vertex moments has bounded derivative on this ball and is performed only on the passing reading.

For the level telescope, at every level use the same expansion in the partial sum and in its restriction, just as in [I, lines 3371–3392](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3371). Write $s$ for the prepared singleton corrections and $w_i$ for the remaining levels. Let $C_i$ bound the derivative on the $i$th shift, and choose $q_0<q_1<1$ with top derivative bounded by $q_0$. Use $\gamma_0=1$ and $\gamma_{i+1}=\gamma_i\min(1,q_1/(1+C_i))$. With $W=\sum\gamma_i N_i(w_i)$ and $d=N_{\rm top}(\Delta s)+\sum\gamma_iN_i(\Delta w_i)$ we get
$$
 W'\le q_1 W+\epsilon_0\;,\qquad d'\le(q_1+C_M\epsilon_0)d\;.
 \tag{5}
$$
Indeed the change of an increment due to varying the earlier partial sum costs the second derivative times the size of the old increment. Summing this term uses $\sum N_i(w_i)\le W/\min\gamma_i$ and the fixed number of levels. The derivative from $s$ into the new singleton is included in the top contraction. In an arbitrary ambient direction one first projects the varied identity value onto the commutant in (5) of the graph note. In the prepared top directions that projection acts as the identity. Take $R$ large and then $X$ large at this fixed block. This gives a contraction $\theta<1$ for restarts on the same scalar history. The representatives are covariant on passing data at each level by the preparation and on arbitrary data after the actual failures have been extracted. This is the property needed to continue the construction.

## 5. Returning to a common physical insertion

Let $f$ be a fixed working stop on the common progression. Use a sufficiently fine subdivision of the graph there. At each step form the scalar multipliers for singletons and ordinary adjacencies as in I and the matrices (3) of [the graph note](OPE_INTERSECTIONS.md#4-an-exact-normalisation-on-the-whole-star) at the remaining vertices. Orient all endpoint spaces outwards. For a finite quotient $\Lambda$ write $d^\Lambda_{K,f}$ for the **product of scalar multipliers**, and $A^\Lambda_{v,K,f}$ for the ordered product of the full vertex matrices, coarsest first from the left. Thus the normalised integrand is the bare graph times $d^\Lambda_{K,f}$ with $\ell_v$ replaced by $\ell_v A^\Lambda_{v,K,f}$. The factors are those on the pure graph, with all point sources zero. The multiplication order follows by retaining the vertex ends at every stage. Every full selection contains all first bins at $v$, and joins occur at their outer ends. The intertwiners commute with endpoint gauge changes, so this identifies a deterministic linear combination of bare invariant contractions on the original links.

For the physical insertion we use these same formulae with **cover** numbers, denoted by $\infty$. The point of distinguishing a quotient normalisation is that (5) concerns restarts on the same scalar history. We must convert the numbers before claiming convergence with one prescription in all volumes.

### Fixed-period limits

First use the quotient numbers. At a fixed terminal grid there are finitely many links and intervals. By (5), replacing the open input by bare words $r$ steps earlier and using the restarted factors costs $C_{f,\Lambda}\theta^r$ for the normalised expectation. The terminal selection is a finite polynomial in the entries, the scalar mass is bounded below at this fixed grid, and the terminal contractions have fixed norm. The last $b$ steps of individual scalar and matrix factors change by at most $C_{f,\Lambda,b}\theta^{r-b}$ for $r>b$ by the derivative of the inverse. For fixed $r$ the restarted quantities have limits as $K\to\infty$ by [P, Section 4.7](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L569) and [lines 2551–2555](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2551). More precisely, at the identity a partial selection is a conditional integral of the earlier open word with the retained output fixed. The scalar body has positive density there. Ordinary changes preserve the value on this passing data, so no convergence of the individual choices of decomposition is needed. Apply finite-dimensional convergence to each colour component, then continuity of the inverse on the stated ball. Letting $r$ increase proves convergence of the normalised moments and of every fixed final group of factors. This argument permits a bounded observation on a fixed coarser retained grid by integrating the remaining fixed kernels without further marked operations.

### Ordered comparison of the vertex factors

Let $j_i=f+in$, counting steps from the stop towards finer grids, and let $N_i$ be the shorter period in those output units. Compare the histories at an individual new star by restricting to the preimage of its selected incident bins. In doing so restrict each earlier matrix to the factor **computed for the corresponding subset**. One cannot restrict a full matrix by deleting its other tensor legs. The selection identities commute with this restriction because the coefficient for a subset involves only proper sub-selections and that subset. Thus all ancestors of another incident bin can be deleted. The preimage of the chosen star is a union of at most eight segments of diameter bounded at the working grid. At earlier grids the ratio of its diameter to the period stays bounded by $C/N_i$.

Use the reduced exponents of [I, lines 3397–3405](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397). A record smaller than a fixed fraction of the period lifts around the specified preimage. Failures and old supports are included prior to any fold. The remaining tails cost $C_Me^{-c_M N}$ for output period $N$. The inverse step respects the same comparison because
$$
 F^{-1}-\widetilde F^{-1}
   =F^{-1}(\widetilde F-F)\widetilde F^{-1}\;.
$$
For its series of records all factors meet the same vertex. In particular, a conflicting lift in a product requires a long *total* support. The per-step bound is $C_M$ on the reduced ball, without any contraction requirement there. Summation from the common bare input as in [I, line 3403](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3403) gives, for each scalar or matrix factor at step $i$,
$$
 \|R_i^\infty-R_i^\Lambda\|\le C e^{-cN_i}\;,\qquad
 \|R_i^\Lambda\|+\|(R_i^\Lambda)^{-1}\|\le C_0\;.
 \tag{6}
$$
The same bounds apply to the cover. Comparing finite larger repetitions first defines the cover numbers by a Cauchy limit. In particular the fixed-$i$ continuum limits on the cover follow by first taking the finite-quotient limits and then enlarging the auxiliary period uniformly in $K$.

At a vertex write $P_i=R_0^\infty\cdots R_{i-1}^\infty$ and $Q_i=R_0^\Lambda\cdots R_{i-1}^\Lambda$. For $P_0=Q_0=1$ we have the exact identity
$$
 P_{i+1}Q_{i+1}^{-1}-P_i Q_i^{-1}
   =P_i(R_i^\infty-R_i^\Lambda)(R_i^\Lambda)^{-1}Q_i^{-1}\;.
$$
Thus for $k$ steps, including any bounded exceptional first ratio,
$$
 \|P_k Q_k^{-1}-1\|
 \le C\sum_{i=0}^{k-1} C_0^{2i+1}e^{-cM^i N_0}
 \le C' e^{-c'N_0}\;.
 \tag{7}
$$
Interchange the two histories to bound the inverse. In (7) the length of the prefix is the distance from the **stop**, not the distance from the microscopic input. The tails are uniformly summable. Fixed prefix convergence therefore proves convergence of the ordered ratio, with invertible limit. This is what permits the use of the same physical coefficients on all periods without assuming any bound on $A^\Lambda_{v,K,f}$ alone.

For the scalar factors at most $C L_f M^i$ bins enter at step $i$, where $L_f$ is the terminal interval count. Summing the near-identity logarithms of the ratios costs at most $C L_f e^{-c'N_0}$ by (6). These ratios and reciprocals have limits by the same fixed-prefix argument. At the fixed quotient use the scalar ratio and replace each terminal covector by $\ell_v P_k Q_k^{-1}$ in the quotient-normalised calculation. The full colour basis is finite, hence this gives the cutoff limit in the cover scheme. The same argument limits the matrix change when shortening an array of a fixed finite number of graphs.

### Different ends and mixed observations

For a fixed graph one can refine $f$ by any fixed number of ordinary steps. The normalisation changes by the product of the omitted final factors, with the coarser ones on the left, and by their scalar companions. These are invertible in the cutoff limit. When $f=q_*(Q)$ for a uniformly shrinking family and a fixed further refinement suffices, the number of affected intervals per step is bounded independently of $Q$. The conversions then cost bounded constants. They may mix the final tensors. This shows why $q_*(Q)$ in [Section 5 of the graph note](OPE_INTERSECTIONS.md#5-consequence-if-the-graph-iteration-closes) can be fixed before the order of the OPE. No comparison of $O(Q)$ noncommuting factors without (7) is needed.

For mixed insertions the pure numerical factors are unchanged. In the joint logarithm a term with a point and a graph interval contains a path from the point to that interval. Use the incidence sum for both bin operations in Section 3 and the $e^{-cD}$ obtained by decreasing the output exponent on a support spanning distance $D$ in output units. The change of point units costs at most $R_0^m$ as in [P, lines 2585–2603](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2585). There is no new adjacency between a spectator path and a graph. At fixed geometry one can therefore make the retained-field replacement of [P, lines 2605–2613](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2605) with the same bounds. Earlier divergence adjustments differentiate later noise and miss the original microscopic graph. After replacing the points on a fixed retained grid the fixed-period limit above applies. The displacement estimate of P then removes the point rounding.

At fixed positive separations, reflect the entire configuration in a fixed enclosing cell, shorten to twice its side and use the finite-period estimate on the reflected list, with reflected conjugate vertex tensors. Equation (7) and the scalar comparison apply on the shorter cube. This gives uniform upper bounds and the point modulus on large periods. Diagonal extraction on the countable native graphs and a basis of each finite tensor space gives common periodic limits after refinement. This argument alone does not show uniqueness of these limits, or that the old simple-loop data already determine the new ones.

## 6. Joining the graph and the OPE

For a fixed order take the first grid satisfying the requirements of [the OPE proof, Section 2](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L189), refining $q_*(Q)$ by a bounded number of steps if needed. Use pure cover factors and the period comparison in the weak norm with fixed intertwiners. More explicitly the projection in (2.19) of that proof commutes with (4) of the graph note. Each matrix acts on endpoint indices, and the values on a repeated field and the failure substitution affect only the coefficients. The new hyperedges have bounded valence. The two sums of Section 3 give the analogue of (2.20) of that paper. The weak error thus obeys the same recurrence (2.13), including in the presence of the point variables.

At the join take the whole graph or none and contract with its invariant tensors. In the partition formula one groups all incident legs needed by a tensor in the same selection. On any summand the new contraction costs at most a fixed constant times the product of the projective norms, since the total terminal slot count is bounded. Keep all vertices and paths to the new root in the support. At empty failures the new coefficient is gauge invariant and independent of the auxiliary choices on passing data by full contraction. The changes on other data preserve actual extraction by Section 4. The grouped scalar thus starts on the bottom level of the polynomial estimates with bound $C_\xi\rho^{-\sigma-\xi}$. The pre-existing quotient discrepancy and the entries reaching other copies have the exponential estimates in their own units by Section 5 and the weak comparison.

The rest of [the OPE paper, Section 3](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L456) is scalar. Matching through weight $D$ and using the reflected witnesses gives (6) of the graph note with the same coefficients for all truncations. The limit is taken at fixed graph before shrinking. For ordinary fixed spectators this argument uses no vertex at a point field. For a cumulant, distinguish a graph as a **single renormalised insertion** from a product of several disjoint renormalised insertions. A cumulant separating two touching bare traces needs its own contact prescription.

## 7. Scope of the proposed proof

The algebraic identities, top derivative and ordered comparison are explicit. The substantial analytic extension is that the open construction with several uncontracted colour indices at a common site has the same uniform norm margins as the interval construction. The checks in Sections 1–4 are the proposed proof using I, including its raw expansion prior to taking traces. A review should in particular check the ambient coefficient ball, the two changes at failed data and the uniform derivative of the star inverse in the free-block norms. Neither the stated simple-loop theorem of I nor perturbative renormalisability at a crossing includes that extension as a stated result.
