# Replacing the entire periodic row by a finite spatial observation

Use the Wilson sequence with the common straight prefix, local comparison, bounded restarts and positive selectors of [the history estimate](YM4_History_RG.md). Use the one-face and translation results of [the distant-face argument](../Archive/10-Time-faces/YM4_Remote_Face.md). Use any of the compact connected simple groups there. Put $a_i=uL^{-i}$ on a reached grid with at least one preceding step and work on a fixed residue. A box in the following assertion is **finite before the microscopic limit**, independently of the period. It is allowed to grow as the time interval shrinks.

Let $D_i$ be a compatible number of reached mesh steps comparable with $L^{9i}$, with the divisibilities specified below, and set $w_i=i^{70}a_i$. Let $\mathcal A_i$ read all the original links in
$$
       |x|_\infty\le 3D_i a_i,\qquad |t|\le w_i .
$$
On every physical column $v$ of the selected representation one has
$$
               \lim_i \operatorname{dist}_2(jv,L^2(\mathcal A_i))=0 .       \tag{1}
$$
The estimates below apply also to the joint competitors at the cutoff in the ordered limits. In particular the cutoff-level version for a bounded packet holds for a family varying through the limits. The assertion concerns the full spatial observation. It imposes no opening at a prescribed sphere.

The proof uses an entropy comparison on the **reached marginal** and a return to the Wilson probability for translation analyticity. There is no finite-range assumption on the log of the reached marginal. First work without selectors. All entropies of a finite set of links are minus relative entropies to product probability Haar measure on those links, denoted by $h$.

## The log density on large periods

Write $P_N$ for the probability of the reached links on the ordinary cube with $N$ reached sites per side. Use links with a positive assigned direction, based at their initial vertex. In the notation of [the mandatory coefficient comparison](YM4_Local_RG.md#the-relative-error-for-the-mandatory-coefficient) write the density as
$$
           \log p_N(V)=N^4 c_N+A_N(V),\qquad
           A_N=-S_N+\log F_B,\qquad
           c_N=b-a_i^4 p_K(Na_i).
$$
In the last expression $p_K$ denotes the Wilson pressure in physical units. The [scalar iteration](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2206) keeps the same $b$ on all these periods. We use periods $N\ge D_i$ compatible with this prefix. By the [pressure estimate](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2378),
$$
                   |c_N-c_{D_i}|\le C a_i^4/(D_i a_i) .          \tag{2}
$$
Indeed on varying a single length the extensive log term in that direction is unchanged after division by the volume, and the remaining term is bounded by a constant divided by the smaller length. The constants can be used in the cutoff upper limit. A change of $k$ links changes $A_N$ by at most $C i k$ by the last normalised chord, before integrating the preceding variables. In particular $|A_N|\le C i N^4$, by comparison at the identity, including the finite corrections.

Here is the local energy comparison needed for entropy. There is a bounded reading $a$ of radius $i^{30}$ in grid units, common to these periods, with $\|a\|_\infty\le C i^{C}$, such that for large $i$
$$
  N^{-4}\mathbb E_{P_N} A_N
            \le \mathbb E_{P_N}a + e^{-c i^2}.                  \tag{3}
$$
On a globally sparse configuration at period $D_i$, including any fixed increase of the sparsity count, one also has
$$
     |A_{D_i}-\sum_z a(\tau_z V)|\le D_i^4 e^{-c i^{24}} .         \tag{4}
$$
Sparseness here uses at most $i^3$ defects above a sufficiently small fixed threshold in each box of side $i^{100}$, or a fixed multiple of this count. At any one box the failure probability at $P_N$ is at most $e^{-c i^2}$, independently of $N$. This is the calculation of [simultaneous sparsity](YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube) **before** its union over the physical period. The short cube count in mesh units is $b_i^4$ with $b_i\asymp i^{1/64}$, and at least $c i^3/b_i^4$ disjoint cells pay $e^{-c b_i}$ each up to the polynomial position choices. The shortened chessboard bound uses the same common stop for the large period. One may use instead the [fixed-cell bound](YM4_RG_Fixed_Defects.md#returning-to-the-original-volume) with that same growing count. We use this probability estimate only for the unselected measures. As throughout these comparisons, the periods and cell sides are chosen with the common blocking divisibilities.

To verify (3), use the short ordinary terms and join failed labels to distance $10r$, $r=\lceil i^{24}\rceil$. Admit a component for the local sum only if it has at most a fixed multiple of $i^3$ members, has diameter at most a fixed multiple of $r i^3$, and its short coefficient $f_C$ has modulus at least $e^{-C_0 i^{13}}$. The constant can be taken for the increased sparse count in (4). Assign $\log|f_C|/|C|$ to each member of the component. This assignment uses a ball of radius $i^{30}$ even to decide a rejection. Include the sign of $-S_N$ in $a$. All cover terms are taken with the same local rules as in the cited proof.

Expand in the deleted records, keeping the absolute bound one for the residual short sums in **every unadmitted component**. Factor out all admitted $|f_C|$. A long record of size $s$ meets labels in at most $1+C s/r$ admitted components. Their inverse factors cost at most $\exp(C_0 i^{13}(1+C s/r))$ and are absorbed by the spare exponential in the record norm. For shorter finite corrections use the exponential in the shortest period as well. Summing over disjoint records and then dropping disjointness gives
$$
        F_B\le \prod_{\rm admitted}|f_C|\,\exp(C N^4 e^{-c r}).
$$
The ordinary truncations satisfy the corresponding additive bound by incidence. This upper estimate works even in an arbitrarily large volume with exceptional components. In the sparse case all components are admitted by (2)–(3) of the mandatory comparison, and reinserting the deleted records changes the ratio by at most $\exp(C D_i^4 e^{-cr})-1$. This proves (3)–(4). The fixed polynomial bound in (3) in fact suffices without charging the exceptional components any loss in (3).

## Joining pieces on a finite spatial cube

Fix a compatible physical length $B_0$ much larger than the time diameter of the packets under consideration. Use $p=B_0/a_i$ an integer and $m=\lceil i^{34}\rceil$. Take $D_i$ a multiple of $2p$ and of the cell periods needed for the array argument below. The choices can use a sufficiently large fixed compatible multiple in the definition of $D_i$.

Take the marginal of $P_N$ on a $D_i^4$ array, with $N$ much larger than $D_i$. Leave all $D_i^3$ spatial positions together. Split time at multiples of $p$, retaining $m$ levels on each side of every internal division as a shared part of its two consecutive pieces. Omit overhangs at the ends of the array. Form a probability $Q$ by drawing the first piece with its marginal and then drawing each new piece with its original conditional law given the overlap alone. This construction uses the true marginal, including all outside integrations. It has the following properties.

* Every piece has exactly its original law. The two pieces on the sides of an internal division are conditionally independent given their common part, with their original conditional laws.
* The entropy can only increase relative to that of the entire array, by the chain rule. By subadditivity and translation invariance the latter entropy per site is at least $h(P_N)/N^4$. One can use the cover by all translates of the array on the torus, applying the chain rule in a common order and enlarging each past to the whole past in that order. The inequality works for these negative differential entropies. All finite densities have finite entropy by the last noise bound.
* Every ordinary local inspection of radius $i^{30}$ away from the outer boundary of the array has the same law as at $P_N$. This includes inspections across an internal division. With probability at least $1-e^{-c' i^2}$ all the boxes of side $i^{100}$ **inside the array** satisfy the sparse bound with a fixed increased count. Indeed a box meeting a division can be split between the two pieces. Apply the one-box bound in each piece and sum over $e^{O(i)}$ positions. For defects using a plaquette use the spare overlap. Near the outer boundary count only complete plaquettes.

View $Q$ on the $D_i$ torus by the assigned initial vertices. The closing links need not be regular. We claim
$$
       D_i^{-4}\,\mathbb E_Q A_{D_i}
          \ge \mathbb E_{P_N} a
                        -C i^C/D_i-Ce^{-c i^2}.                  \tag{5}
$$
Here is one detail about closing the cube. On the preceding good event use a cubical boundary a distance between $i^{40}$ and $2 i^{40}$ from its ends, in every direction. Near this boundary eliminate defects above a smaller fixed threshold by the [cube repair of the local comparison](YM4_Local_RG.md#removing-a-group-of-failures-in-an-auxiliary-comparison). More explicitly start with boxes around all defects of this smaller threshold in the array and merge close boxes as in that proof. No chain can first exceed $C i^3$ constituent defects since at that first merger its side would be $O(i^3)$ by the sum-of-sides bound, violating the sparse count. Use only the final boxes that meet the chosen boundary with a fixed extra margin. They have complete boundaries free of the smaller defects, and all these changes are in a strip of width $O(i^{40})$. Use the repair with output threshold small enough for the next boundary construction. Take the initial smaller threshold for these two successive uses at the start of the sparse comparison.

Thus the chosen large cube has small defects on its entire three-dimensional boundary. Use the boundary vertex frames of that same repair, in which the tangential links there are close to identity. Extend the frames arbitrarily to the vertices. In those frames set the torus links outside the cube and the links going out of the cube to identity. Every plaquette crossing the boundary then has small defect, since every unchanged edge of such a plaquette lies on the boundary. Restore the frames. This only constructs a comparison configuration, without changing the probability or its entropy. It is globally sparse at the threshold for the mandatory comparison, including near the closing faces. At most $C i^C D_i^3$ links have changed, so the cost for the original log density is at most $C i^C D_i^3$. Apply (4), dropping the same polynomial boundary strip from the local sum, including its inspection radius. On the exceptional event use the absolute bounds on $A_{D_i}$ and $a$. This proves (5).

Consequently the relative entropy satisfies
$$
 \begin{split}
  D_i^{-4}\mathcal H(Q\mid P_{D_i})
   &=-D_i^{-4}h(Q)-c_{D_i}-D_i^{-4}\mathbb E_Q A_{D_i}\\
   &\le C i^C/D_i+C e^{-c i^2}+C a_i^4/(D_i a_i)=o(a_i^4).
                                                                  \tag{6}
 \end{split}
$$
Indeed $-h(P_N)/N^4=c_N+N^{-4}\mathbb E_{P_N} A_N$. In particular the entropy cost per **physical** four-volume tends to zero. No closeness in variation for the whole array is needed.

## The expectation at an internal division

Fix a real bounded reading $D$ in a fixed spacetime box about time zero. Allow its dependence on the cutoff and outer period to be arbitrary. Use the local backwards sampling of [(10)–(11)](YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) on a fixed comparison cube. Denote the average reading given its needed reached variables by $d(V)$. Translate this same rule along with the packet. In particular the internal colouring and all auxiliary choices need not have translation invariant laws on different placements. The function uses only a $C i^{60}a_i$ enlargement. Put $\widehat D(U)$ equal to its forward average with the local completion of [the history comparison (5)](YM4_History_RG.md#keeping-the-entire-exterior-at-the-resolution-of-the-coarse-mesh). Then
$$
     \mathbb E_{P_N} d=\mathbb E_{\mu_N}D+O(e^{-c i^{3/2}}),         \tag{7}
$$
in ordered upper limit, with $\mu_N$ the unselected Wilson probability on the input period. This follows by locality of the forward coupling and the history comparison. We use the placement on the common grids, preserving the designated grid phase. For a fixed list of compatible displacements all are reached displacements at large $i$.

Place copies at a fixed positive density in **physical** volume, at the internal time divisions and an even spatial subgrid of fixed physical spacing, staying away from the outer boundary. Use one cell size large enough for the given box, a fixed interval of time displacements $u$ and a margin for local completion. Take $B_0$ a sufficiently large even multiple of this size. Every displaced box in the interval is in the two adjacent pieces. The interval contains $0$ and an open subinterval where the whole displaced packet is strictly on the later side of the overlap. The copies are identical translates with respect to the reached grid. Let $M$ be their count, comparable with $(D_i a_i)^4$. Use the same placements throughout the displacement interval. Write
$$
        q(u)=M^{-1}\sum_\alpha \mathbb E_Q \tau_{\alpha+u}d ,
$$
where $u$ is a time displacement. We claim, in ordered limits followed by $i\to\infty$,
$$
                  q(0)-\mathbb E_{P_N}d\ \longrightarrow\ 0 .     \tag{8}
$$
There is no spatial invariance assumption for $Q$.

Here are details of the return to the original Wilson law. For a fixed finite difference along the interval put $C=\Delta_v^k\tau_u d$ of bound $L_0$ and $C^\circ=\Delta_v^k\tau_u\widehat D$. For either sign and fixed $0<\lambda\le1$ the entropy inequality gives
$$
 \pm M^{-1}\sum_\alpha\mathbb E_Q\tau_\alpha C
  \ \le\ \frac{\mathcal H(Q\mid P_{D_i})}{\lambda M}
       +\frac1{\lambda M}\log\mathbb E_{P_{D_i}}
                    \exp\big(\pm\lambda\sum_\alpha\tau_\alpha C\big).
$$
In the second term use the forward integral conditional on the microscopic field. For each cell the joint reached output used by its whole difference can be generated in a local enlargement of the union. For these disjoint enlarged cells this changes the joint integral of the positive exponential by a factor at most $\exp(C_k M e^{-c i^{3/2}})$. Indeed use the [relative forward comparison (2)](YM4_RG_Fixed_Defects.md#local-cylinders) with collars of at least $i^{62}$ grid units about the compact patches. At step $l\ge i$ the margin in that step's units is at least $c i^{62}L^{(l-i)/2}$. The sum of the log costs is bounded by
$$
    C M\sum_{l\ge i}(1+l)e^{C l}
                          \exp(-c i^{62}L^{(l-i)/2}).
$$
The allowed choices in the smaller patches agree at matching inputs, and the estimate is pointwise in the retained chord outputs. One may first compare both kernels to the truncated interior rule. Thus the estimate applies to positive integrands with no factor exponential in $M$ outside the displayed log cost. The local moment generating function for a cell is bounded by
$$
              1\pm\lambda C^\circ+
                  C_k\lambda e^{-c i^{3/2}}+
                    \tfrac12\lambda^2 L_0^2 e^{\lambda L_0}.
$$
Use the matching translates in this first moment, since switching from the common enlargement to the separate completions costs the one-cell forward error. The right side is nonnegative. Apply the Wilson mixed chessboard bound to these functions, using one for the unused cells. With $\mathcal N$ the full reflected root on the $D_i a_i$ cube the upper bound for the logarithmic term divided by $\lambda M$ is therefore
$$
    \mathcal N(C^\circ)+C_k\lambda+
                          C_k(1+\lambda^{-1})e^{-c i^{3/2}} .
$$
This step uses only the Wilson pressure and reflections on the original lattice. It does not assert reflection positivity of the reached law.

For every fixed $k$, [the translated array estimate (7)](../Archive/10-Time-faces/YM4_Remote_Face.md#continuation-through-the-near-face) gives
$$
     \limsup \mathcal N(C^\circ)\le C_1 k!(C_1|v|)^k
$$
locally on the common dense mesh. The constants are independent of $k$. Indeed $\widehat D$ has a common bound and support. Shorten first to the fixed comparison cube there, at bounded pressure cost. The real bounds in the auxiliary cuts are uniform on this whole ball of readings. This permits the auxiliary period $D_i a_i$ to increase **after** the cutoff limits, even though the readings change. The cell placement can be shifted in this estimate on any smaller displacement interval, using the same translated copies. The ordinary expectation $\mathbb E_{P_N}\tau_u d$ is constant on the reached displacements.

Take any common limiting difference $q(u)-\mathbb E_{P_N}d$ on the countable mesh. By (6) and then $\lambda\downarrow0$ it satisfies all the preceding difference bounds. The first bound gives the continuous extension. Convolving on smaller intervals and passing to derivatives gives analyticity by Taylor's formula with the uniform factorial bound. The difference vanishes on the later open subinterval by the unchanged one-piece law. This proves (8), including uniformity over cutoff-dependent readings by the subsequence argument. For the entropy inequality the auxiliary input period $D_i a_i$ and the large period $N a_i$ always use the **same** cutoff. All finite-volume bounds used for the former are uniform in the choice of the readings from the latter. One may take subsequences in cutoff first, then in $N$, then in $i$, separately for each fixed countable list of displacements and differences.

## Recovering the conditional prediction

Take a bounded upper packet $F$ with fixed positive clearance, real to start. Apply (8) to $D=(\Theta F)F$ with the central time at the division. At sufficiently large $i$ the two reverse computations use disjoint seeds. Hence $d=d_-d_+$, where each factor uses its respective side with fixed clearance. This uses one and the same reverse construction for both factors. Let $Y$ be the whole common overlap of their pieces. In the original $P_N$ at placement $\alpha$ write
$$
          b_{\alpha,\pm}(Y)=\mathbb E_{P_N}[\tau_\alpha d_\pm\mid Y] .
$$
Here $Y$ includes all $D_i^3$ spatial sites in this finite array, with its corresponding translate in the $N$ cube. By (7)–(8) and the defining conditional independence of $Q$,
$$
   M^{-1}\sum_\alpha\mathbb E_{P_N} b_{\alpha,-} b_{\alpha,+}
                   =\mathbb E_{\mu_N}(\Theta F) F +o(1).          \tag{9}
$$
The true conditional means of the two original packets given $Y$ in the forward coupling differ from these $b_{\alpha,\pm}$ by $o(1)$ in second norm uniformly in $\alpha$. To see this pair with an arbitrary bounded function of $Y$. Compute $Y$ by the local forward rule on the whole overlap with a collar $i^{63}a_i$. Replacing the forward draws for both the packet output and the overlap by these disjoint computations costs at most $C D_i^4 e^{-c i^{3/2}}=o(1)$ in variation by the same forward argument, uniformly given the microscopic input. The averaged function of the overlap is exterior to the packet enlargement. Apply the [whole-exterior estimate (5)](YM4_History_RG.md#keeping-the-entire-exterior-at-the-resolution-of-the-coarse-mesh) for the respective packet, then undo the change of forward rule. This gives convergence in first norm, hence in second norm by boundedness. In particular no comparison of densities conditional on a prescribed value of $Y$ was used.

Translate each placement back to the origin under the unselected marginal. The raw observations needed to simulate $Y$ are contained in $\mathcal A_i$, including every shift of the finite spatial box in this translation. Thus by conditional contraction the squared norm of either conditional mean is bounded above by the squared norm of the corresponding raw prediction from $\mathcal A_i$ up to $o(1)$. By time reflection these two raw prediction norms are equal, using the symmetric enclosure. By the arithmetic mean bound in (9),
$$
       \mathbb E_\mu (\Theta F)F
                 \le \|\mathbb E_\mu[F\mid\mathcal A_i]\|_2^2+o(1).
                                                                  \tag{10}
$$
For complex packets use conjugation in the first slot, or apply the real assertion twice. The opposite inequality up to $o(1)$ follows by conditioning first on the full row a small fixed $\eta>0$ above zero and the remote end common to the arc. This prediction dominates all the indicated observations for large $i$. Its norm tends to that on the zero row as $\eta\downarrow0$ by the [nested arc identities](../Archive/07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). The displacement assertion is uniform on bounded compact packets with fixed clearance by the positive transfer, or by the same reflected-root translation estimate. In detail the difference of the two prediction squares is the pairing of two opposed copies with one relative displacement of $2\eta$ in the ordinary law after removing the distant face. The translated copy is separated from the other, and its first difference costs $O_F(\eta)$ by the separated translation bound. Equivalently shift the common distant end along with the near end and use the [one-face approximation](../Archive/10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions) at the two placements. In using a fixed shared distant end one can take it just beyond the halfway point along the upper arc at both placements.

At finite cutoff condition $F$ on the full row at $\eta$ and this distant end. Its prediction on $\mathcal A_i$ and on the original two faces agrees with that of $F$ if the latter two faces are in the complementary arc, using the common distant end for the second pair. The squared error to each prediction is a difference of squared norms. Thus (10), the upper bound and the triangle inequality prove (1) for the unselected row prediction, first at fixed $\eta$, then sending $\eta$ to zero.

For positive selectors $g,\Theta g$ apply the same argument to $gF$ and $g$ at fixed selector stage. On the two original faces the selected prediction is the quotient of these unselected predictions. The denominator is bounded below by the fixed positive lower bound for $g$. The raw approximants can be clipped to their ranges before division. Bounded comparison gives convergence in the selected norm for these fixed parameters.

There is an order issue with this last argument. The enclosing box needed for $g$ can depend on selector separation. To obtain (1) with the stated order we give the additional argument below.

## All selector limits before increasing the box

Use the uniform separated-translation result [(15) for the original lists](../../WILSON_LOOP_CLUSTERING.md#removing-the-spatial-average), with the common periodic extraction there. Write $\nu$ for the original selected probability including both weights. We may use its average $\bar\nu$ under **all four periodic lattice translations** for bounded probability comparisons, since
$$
                 \|\nu-\bar\nu\|_{\rm TV}\longrightarrow0          \tag{11}
$$
in the ordered limits. Here both sides are measures on the same finite torus, and (11) concerns even observations that need not stay compact.

For detail, first consider one distant ray average $Z$ in [the bounded selector construction](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md#positive-preparation-of-the-ergodic-state), with $n$ terms at fixed depth $k$, before taking the $\delta$ and concentration limits. It suffices to prove convergence of $\|Z-\tau_y Z\|_2$ to zero uniformly over the four-dimensional periodic translation $y$. We can take the original list combination even under each coordinate reflection, since the sixteen sign projections are available and all non-even parts have zero vacuum function. Indeed every component is invariant under these reflections. Take the reflected restart averages as well, or treat their difference by the restart estimate. One may centre the list combination by a fixed translation before symmetrising, and then use placements with the required clearances.

At fixed upper averaging lengths it suffices by Jensen to consider each unaveraged ray. Expand the squared difference. For the cross term between the two translated copies, for every index of the first ray at most a bounded number of indices of the second have time displacement modulo the period smaller than half the ray time spacing. This is uniform in $y$ since the period limit comes first. Their total cost is $O_k(1/n)$ by boundedness. The same omission covers the self terms. In every other pair replace both bounded restarts by their divided lists with error $C\eta^k$ per pair, $\eta<1$. This is the [interval Hölder and restart comparison](../Archive/09-Boundary-inequalities/YM4_Boundary_Correlation.md#translating-the-selected-law) in two disjoint time cells, uniform in the individual spatial translations and with either orientation of the time separation. The bound on the single restart difference in the normalised Schatten factor is uniform at all those translates. Now (15) there in the clustering note gives the same limiting second moment for all remaining pairs, with the one-point means restored. This last comparison is uniform when the spacing tends to infinity after the cutoff and period. Thus the second norm tends to zero, taking $n\to\infty$ before increasing the depth. The argument applies also to finitely many separate rays with their reflected partners, one ray at a time.

At every fixed even moment the ray averages have bounded moments after these limits, before varying the concentrating function and $\delta$. Indeed repeated indices cost $O_k(1/n)$, and the remaining terms are bounded by the fixed number of disjoint-interval factors, uniformly as the depth increases by the restart comparisons. Interpolate the translation difference to the needed finite moments and telescope in the bounded-degree positive weights. Jensen handles fixed extra averages of displacements. The normalisation stays positive at the fixed selector parameters. This proves (11), with zero obtained before concentration. This use of (15) only requires the two-point assertion, even when the selector is a product.

Now use the reached marginal $P_N^*$ obtained from $\bar\nu$ with the original forward kernels. It is exactly invariant under reached translations. Construct $Q$ with the pieces of $P_N^*$, still comparing with the **unselected** $P_{D_i}$. The entropy bound (6) survives the ordered limits. Here are the changes.

1. Replace $-h(P_N)/N^4$ by $-h(P_N^*)/N^4$. It equals
$$
        c_N+N^{-4}\mathbb E_{P_N^*}A_N+
                           N^{-4}\mathcal H(P_N^*\mid P_N).
$$
The last term vanishes in the period limit by entropy contraction and the fixed bound on the selector density at that stage. The log upper bound in the proof of (3) is pointwise. Thus the very same local expectation used on the right of (5) cancels.
2. At each fixed $i$ one-box sparsity still costs at most $C e^{-c i^2}$ in the ordered upper limit. Localise the forward computation of the inspected box to a fixed microscopic comparison cell with a fixed physical margin, with error $O(\exp(-c/a_i))$ by the forward coupling. Apply (11) and the [selected cell estimate (2)](YM4_Sharp_Row.md#control-of-close-pairs) to its conditional failure probability. In the reflected product keep one factor, bound the others by one and use the ordinary comparison-cube sparsity bound after restoring the forward computation. The sixteenth root only changes the exponent constant. By translation invariance this works at every placement. The count $e^{O(i)}$ in (5) is fixed through the ordered limits.
3. For (8) the original one-piece expectation is now that under $P_N^*$. The positive exponential in the entropy argument still uses $P_{D_i}$ and the ordinary microscopic chessboard bound. For (7) and the comparison with the two conditional means use (11) on bounded joint functions and then the selected whole-exterior bound exactly as before. All projection norm comparisons under changes of law can use the variational formula with predictors clipped at the fixed packet bound. This costs a fixed multiple of variation even for a changing observation space. Thus no factor depending on the number of possible outcomes occurs.

It follows that (10) holds with $\nu$ in the ordered limits. Revert to the original positive selectors on the two temporal arcs for the upper bound and the nested predictions following (10). Their Gram identities and continuity hold by the selected construction. This proves (1) on bounded compact positive-clearance packets in the prescribed order. Finally the [bounded restarts in reflection norm](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md#the-marked-observable-in-one-common-blocking-history) and contraction extend (1) to the divided lists and all physical columns. Equivalently use the compact-packet space if its identification is invoked. Gauge averaging of the raw approximants preserves the spatial and temporal enclosure and decreases the error for invariant columns.

This replacement permits time width $w_i$ on the **whole** box. The conditional observation at an internal division uses the whole spatial array in that width. In particular this argument alone does not commute a decreasing temporal germ with a spatial exhaustion.

## A Markov property on the physical space

Here assume the [identification of the compact packet space (9)](../Archive/02-Reconstruction/YM4_Measured_RG.md#the-compact-reflection-space) with its extra hypotheses. In the ordinary selected probability generated by bounded compact histories, let
$$
 \mathcal R_t=\bigcap_{\epsilon>0}
      \sigma\{\text{all bounded compact readings at times in }
                                           (t-\epsilon,t+\epsilon)\}.
$$
Complete the fields, and let $\mathcal M_t$ be the subfield of temporally continuous events. In defining a reading one may use a family on its whole compact region. The intersection is **outside** the spatial exhaustion. Then
$$
         V_t\mathcal H=L^2(\mathcal M_t),\qquad
    \mathbb E[V_{t+h}v\mid\mathcal F_{\le t}]=V_t T_h v
                          \quad(h>0).                            \tag{12}
$$
Here $\mathcal F_{\le t}$ may include the right germ, by first conditioning at $t+\epsilon$ and taking $\epsilon\downarrow0$. The time-reversed formula holds too. In particular multiplication by any bounded function of $\mathcal M_t$ is defined on the physical space in this representation. No localisation of an arbitrary such multiplier in a bounded cone is implied.

The inclusion from left to right follows from (1) and continuity of the physical rows. More precisely the bounded continuous functions in the field are closed under bounded products and limits in probability under a common bound. Truncation and continuous functional calculus give the identification of the continuous subspace with $L^2$ of its continuous events, using continuity sets for the latter. Conversely let $Y$ be a bounded continuous germ function. Translate it by a small positive time $\eta$. Approximate the translate by a bounded compact packet with positive clearance and arbitrarily small ordinary error, staying in $(\eta/2,2\eta)$ relative to $t$. Its conditional prediction onto the full reflecting faces at $t$ belongs to $V_t\mathcal H$ by the compact-packet identification. The continuous germ $Y$ itself is measurable in the full row space by the two-end argument, or equivalently as follows. In the same way approximate its negative translate by a bounded compact lower packet. The two packets converge to $Y$ in ordinary second norm. Their inner product is the inner product of their predictions on the two faces by the periodic Wilson identity, at each fixed approximation through the ordered limits. By contraction both predictions therefore converge in second norm to $Y$. This proves the reverse inclusion without a row-density assumption.

Finally the past-future conditional independence on $\mathcal M_t$ follows first on compact packets of strictly positive opposite clearances. Their predictions on the full pair of reflecting faces lie in $V_t\mathcal H$ and hence are $\mathcal M_t$ functions. The two-face product identity can be multiplied by an arbitrary bounded function of these faces. This identifies the conditional product on $\mathcal M_t$. Approximate inside the half-spaces, using times $t+\epsilon$ for the first identity of prediction with past up to $t$ and the full germ. Apply the row Gram identity and continuity to let $\epsilon$ tend to zero. These arguments also show that the intersection of the strict past and strict future fields, each completed and generated by its compact packets, has second-norm space $V_t\mathcal H$. Indeed membership in both gives the same two approximations as for $Y$, and translates of every continuous germ admit those approximations. All these conclusions concern the limiting probability, not a time-zero prescription for the divided Wilson integrals.

## Recovering the row from the two observed spatial regions

Fix a prescribed sphere $\Sigma$ of radius $R$. Use (12) and the [reached spherical replacement (5)–(7)](../Archive/02-Reconstruction/YM4_Reached_Spherical_Layer.md#conditional-independence-on-the-reached-grid). Let $\mathcal D(J)$ be generated by all the physical scalar measurements in [the measured reconstruction](../Archive/02-Reconstruction/YM4_Measured_RG.md) with measurement times in the open interval $J$, using only compact placements strictly inside or strictly outside the sphere. Each placement has positive spatial clearance of its own. Times may be restricted to the compatible dense group. Then
$$
 \boxed{\displaystyle
 L^2(\mathcal M_t)
     = \bigcap_{\epsilon>0} L^2(\mathcal D((t,t+\epsilon)))
     = \bigcap_{\epsilon>0} L^2(\mathcal D((t-\epsilon,t))).}      \tag{13}
$$
In particular every physical row value is determined separately by the earlier and later observations at the two sides, with no additional measurement on the sphere. The corresponding physical sharp projections commute with $p$ throughout their individual open intervals by the two memberships. The time intervals of commutation are not assumed uniform over a generating family in (13).

We verify first a detail of the spherical replacement. Its target $E$ can include **all** the links in $|x|<R+2\eta$, $|t|\le w_i$, with the exterior $\mathcal O$ as in (6) there. The same display, marks, gauge choices and exchange estimate (5) suffice. Indeed for each target link the reverse dependence radius is at most $C i^{60}a_i$, so the reached arguments needed within $|x|\le R+\eta/2$ are in the time interval $|t|\le i^{240}a_i/4$ of $Y$, and the rest are in the direct display. The only reverse seeds shared with $\mathcal O$ are in the same spatial overlap $|x|\ge R+3\eta/2$ as before. Their conditional kernels use the local forward computation with the same margins, now also for time links. The six cap calculations are unchanged because the target in (5) already includes the entire time range. In particular the centre freedom allowed in that estimate is common to the inner bank, not a new centre choice per time link. The simulation uses the same compact raw observations with the gap $m_i a_i$, $m_i=\lceil(1+\log i)^6\rceil$, through times of modulus $4i^{240}a_i$.

Fix a bounded $Y_0=V_0v$ and put $C=\|Y_0\|_\infty$. Take a raw approximation from (1) clipped to $C$. Retain its arguments outside the ball of radius $R+2\eta$ and use this replacement on all the others. If the raw approximation is $B_i$, compare its square error to $\tau_s B_i$ with $s$ compatible between $6i^{240}a_i$ and $8i^{240}a_i$. All arguments of the latter are exterior. The integrated error for the random replacement is at most
$$
            \|B_i-\tau_s B_i\|_2^2+C' C^2 e^{-c i^{3/2}}=o(1)
$$
by (1) and row continuity. Average the fresh draws. Thus $Y_0$ is approximated by bounded functions $C_i$ in the finite spatial box enlarged by a fixed amount, using only the two banks with that gap and times of modulus at most $4 i^{240}a_i$. The entire exterior comparison is essential since $B_i$ may use a box depending on $i$.

At **fixed** $i$ use [(8) of the measured comparison](../Archive/02-Reconstruction/YM4_Measured_RG.md#consequences-after-the-ordered-limits) at a further index $k\to\infty$ on the two separated compact regions. Enclose the outside part in an annulus with outer radius large enough for the finite box, using the simply connected rounding there. Allow less than half the spatial clearance and less than $i^{240}a_i$ of extra time. The two kernels apply successively since the other region with its enlarged input is exterior in each application. Compare the joint replacement of $C_i$ to $\tau_s C_i$ now choosing $s$ between $12i^{240}a_i$ and $14i^{240}a_i$. As before the ordinary square error is bounded by the untranslated comparison plus $o_k(1)$ at fixed $i$. At each fixed $i,k$ the conditional average is approximable by physical tables by the continuous finite-dimensional kernel argument of the measured comparison, also for varying bounded microscopic readings. Thus $V_0v$ is a second-norm limit of these tables with supports in $|t|\le 5i^{240}a_i$ and with all spatial supports strictly clear of $\Sigma$. Translate the tables by a compatible signed amount of modulus between $6 i^{240}a_i$ and $8i^{240}a_i$ and use continuity again. This proves inclusion in both intersections. Remove the bound on $Y_0$ by (12) and truncation.

For the reverse inclusions every element of either intersection lies on the corresponding strict side of $t$. For example a bounded element $Y$ of the earlier intersection can be paired with any bounded compact earlier packet of strictly positive clearance. Approximate $Y$ in ever shorter intervals and condition the packet onto the row just before each interval. Its predictions converge in second norm to the prediction onto $\mathcal M_t$ by the Markov identity in (12). It follows that $Y$ pairs just as its projection onto $\mathcal M_t$ against all such packets. Since $Y$ itself belongs to their closed span and so does $\mathcal M_t$, this proves the assertion. The other side follows by reversal.

For a fixed compatible $s>0$ the squared prediction gain for $V_0v$ over $\mathcal M_s$ from $\mathcal D((0,\epsilon))$, $0<\epsilon<s$, is therefore exactly
$$
                  \langle v,(1-T_{2s})v\rangle.                   \tag{14}
$$
This identity is already valid for the entire open interval at fixed $\epsilon$. There is no restriction to a simultaneous finite schedule of common commutation clearance in it.

## Accuracy for compact packets at a fixed positive distance

For each fixed compact enclosure of the packets, fixed positive time clearance and $M<\infty$, take the packet bound to be one. By replacing $L^{9i}$ by $L^{P i}$ with a sufficiently large **fixed** $P$ in (1)–(10), the error in the scalar (9) is $O_M(a_i^M)$. This is for the selected limits too. The proof does not require a rate in (11). In fact one may replace the prescribed exponential by $\exp(i^{6/5})$ and get an error smaller than every inverse power of $1/a_i$, still taking the box before the cutoff limit. In this case the counts used in (3)–(6) are $\exp(O(i^{6/5}))$, absorbed by the one-box probability $e^{-c i^2}$ and by the forward errors. The following argument is useful because a qualitative uniqueness theorem alone would not give this accuracy.

Use the entropy and array inequality for any **linear combination** of the translates in the fixed displacement interval, at the finite collection of reached displacements $u\in a_i\mathbb Z$ there. Take any real coefficients $b_u$ with $\sum|b_u|\le1$. The common local enlargement in the proof of (8) works for their union and the moment bound uses the unit supremum. Replacing the separate forward completions in the first moment costs the one-packet error by this same first-norm bound. Let $\mathcal N_i$ denote a limiting seminorm of the reflected roots on the span of the translated $\widehat D$, taken at this fixed $i$. Along any such extraction, after the ordered limits,
$$
 \left|\sum b_u q(u)\right|
     \le \mathcal N_i\left(\sum b_u\tau_u\widehat D\right)+\delta_i ,
 \quad
 \delta_i\le C\left(a_i^{-4}i^C/D_i+1/(D_i a_i)
                                   +e^{-c i^{3/2}}\right)^{1/2}. \tag{15}
$$
Choose $\lambda$ of the order on the right in the entropy bound. Use a common extraction also for the additional compatible displacements of the **microscopic** table $\widehat D$ in a slightly larger interval. This last set of displacements can be dense at each fixed $i$ since the entire local algorithm moves with the table. Only the comparisons to $q$ use the reached mesh. All seminorms can be extracted on finite rational sums first by their common bound by the sum of the absolute coefficients.

Apply real Hahn–Banach to the graph of the map $b\mapsto\sum b_u\tau_u\widehat D$ with norm given by the seminorm plus $\delta_i\sum |b_u|$. The functional on the translated tables extends to the whole microscopic translated span with bound one in $\mathcal N_i$ and leaves an error bounded by $\delta_i$ at every reached displacement. Thus $q(u)$ on this mesh is within $\delta_i$ of a function $f_i(u)$ with a uniform analytic bound on a complex neighbourhood of the interval. Indeed the difference estimates of (8) apply to the extended functional on the compatible group. They are uniform also at the **fixed** auxiliary periods once these are large enough, by shortening to the fixed comparison cube before applying the derivative bounds there. Convolution and Taylor expansion give the uniform neighbourhood on compact subintervals. Use cell placements with spare room for the slightly larger interval in this argument.

For completeness the small error propagates from the one-piece subinterval on the discrete grid. Subtract the constant one-piece expectation from $f_i$. On a smaller real interval of width $r$ inside that subinterval use $n$ equally spaced nodes rounded to the mesh with spacing at least $r/(2n)$. The interpolating polynomial costs at most $C_2^n\delta_i$ at all real points within $r$ of the interval. Indeed the denominator at index $j$ is bounded below by $(r/(2n))^{n-1}j!(n-1-j)!$, with $0\le j<n$. The derivative remainder costs at most $C_3(C_3 r)^n$ by the uniform analytic bound. Choose $r$ small and then $n$ a small fixed multiple of $\log(1/\delta_i)$, using the stated positive upper bound in place of $\delta_i$ if needed. Then $n a_i=o(r)$. Iterating a fixed finite number of times towards zero gives an error $C\delta_i^\gamma$, $\gamma>0$ depending only on the physical geometry. Restore (7) and use two real parts when necessary. This proves the quantitative assertion by choosing $P$ after $\gamma$.

For a bounded positive-clearance packet with column $v$, take the larger of these choices of $P$ for $M=2$. Then the squared norm error in (1) is
$$
        \operatorname{dist}_2(V_0v,L^2(\mathcal A_i))^2
                                  \le C i^{70}a_i.                \tag{16}
$$
Indeed (10) now has the scalar error just proved. Use the full reflection pair at a time $\eta$ between $2w_i$ and $3w_i$ for the upper bound. The difference of the two prediction squares is $O(\eta)$ at a fixed clearance, by the heat estimate on the packet with half its clearance removed. The conditioning at $\eta$ is done at every fixed $i$ before sending $i$ to infinity. The triangle estimate after (10) gives (16). The same proof using (6) of the spherical comparison as in (13) gives a squared approximation error $C i^{240}a_i$ on the corresponding compact raw observations off the sphere. This uses the displacement cost for this packet in addition to (16). The index for replacing these last observations by physical tables can still be increased freely at each $i$. No uniform estimate with the same constant is made for an arbitrary bounded local operator in the reconstructed net.
