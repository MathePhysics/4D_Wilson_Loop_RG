# A support tail for the actual divided insertion

Use the straight construction of [IV, open intervals](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2409), with its common scalar history and fixed final physical stop on a compatible periodic cube. Let $a=a_j$ be an earlier reached mesh, decreasing towards zero. Fix a separated admissible list of bounded total physical length. The number $m_j$ of its interval slots is $O(1+a^{-1})$. This includes the fixed reflected lists in the [local averaging proof](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1546).

We count cells in **marked** records at mesh $a$. A record has the full connected support $A_p$ of IV, including decisions, paths and auxiliary data. Include bare singleton supports. Count with multiplicity in a product. An occurrence of an ordinary scalar record with no insertion slots is not charged. In particular this is a bound on what the insertion adds to the Wilson density.

## Tail in the integrated expansion

There is an expansion of the actual divided correlation on this cube, with the scalar history retained, such that its contributions $c_d$ of total marked size $d$ at the indicated mesh satisfy
$$
 \sum_d e^{\kappa d}|c_d|\le C_f\exp(C_X/a),\qquad
 \sum_{d\ge n}|c_d|\le C_f\exp(C_X/a-\kappa n).                    \tag{1}
$$
Here $f$ denotes the fixed final stop. The constants are independent of the earlier cutoff and the indicated intermediate mesh, in the compatible cutoff tail. The radius $\kappa>0$ can be fixed for the whole run. The same bound holds in first norm for the resulting densities on the final grid. The expansion can be chosen separately at each indicated mesh. Its grading below refers to the terms in the integration algorithm, not a spectral decomposition of an observable.

In particular a contribution using at least $\delta a^{-2}$ distinct marked cells, for any fixed $\delta>0$, costs at most $C_f e^{-\kappa\delta/(2a^2)}$ for small $a$. This applies to positive density on a fixed area of the sphere even in a neighbourhood only one mesh wide in each of the normal directions. It requires no disjoint private paths and sums all vertex contractions. One can retain the full support labels instead of just the count.

### Tracking size through the remaining integrations

Start with the actual divided open logarithm at the indicated mesh. The input estimate is [(A1)](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2093) and its [iteration](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3371), with the mixed incidence bound as well. Use the spare exponent of the weakest list above the raw input exponent [in the choice of scales](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3281). Multiply each marked coefficient by $z^{|A_p|}$ once, and keep the norm $\sum_d e^{\kappa d}\|h_d\|_{\rm loc}$ for a series $\sum h_d z^d$. Take $\kappa$ below the spare exponent. This norm is submultiplicative in the disjoint-slot algebra. The starting incidence bound in the raw input norm still holds. Even at a fixed slot the bound is on the sum of individual suprema. There is no count of possible networks to add.

Here is a way to finish the integration without requiring any jet cancellation for the graded summands. Keep the original scalar iteration, including its switch. For the marked part use the raw logarithm, restrict to whole bins and rescale the slots. Omit all subsequent marked numerical divisions and changes of representative. An omitted numerical division will be accounted for in the physical prefactor. This continuation only needs the weakest mixed bounds. At $z=1$ the incoming polynomial after extracting the actual failures is the physical one on every selection of slots, with common auxiliary arguments. This property is propagated below. At other values of $z$ the coefficients are only records of this calculation. We do not integrate a modified Wilson action, nor require individual summands to define physical insertions.

Choose a fixed small $\delta_0>0$. Immediately before each remaining step multiply a marked logarithm entry on $D$ by $\delta_0^{|D|}$. This is a homomorphism since repeated slots give zero. On the coefficient of all current slots this costs exactly $\delta_0^{m_i}$, regardless of the number or types of entries forming it. The scalar data are unchanged.

1. **Raw integration.** The deterministic $c(0)$ bound [in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2997) and [(A2)](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2100) bound the resulting nonempty old-slot incidence sum by $C_M\delta_0$ at the enlarged output rate. For $c(0)$ this follows by linearity. A degree $m\ge1$ in (A2) contains at least $m$ old slots with multiplicities, so gains at least $\delta_0^m$. The proof applies to the series norm by keeping the input labels in the absolute product sums. The derivative estimates act on individual chart coefficients, and the scalar inverse and connected scalar sums have degree zero in $z$. The constant part in the marked slots is dealt with solely by the scalar induction. In changing the scalar representative multiply every mandatory coefficient on $I$, also those with marks, by the same scalar compensation, as in [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3350). This uses the reserved failure price and bounded incidence loss there. No marked switch or fold is used. For the raw charts take the same weak input radius every time, using the enlarged output radii and support exponents of (A2). The bound for $c(0)$ uses the truncated common anchor, with the displacement variables omitted. It does not use the top derivative gain.
2. **Restriction.** In the exponential of the marked old-slot entries, join entries sharing an output bin. Retain a component only when it covers all the children of every bin it touches. Indeed two different components have disjoint projected bins, so no other component could supply a missing child. Multiplication within each component joins the ordered runs, and disjoint components exponentiate. This is the [packing argument of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3316) with every entry treated as an entry of the exponential and no complementary reference filling. The logarithm on the new slots is precisely the sum of the retained connected components. Drop the coverage restriction for the upper bound. A bin has at most $C_M$ old positions. The rooted incidence sum after charging the fixed joining paths is $\eta\le C'_M\delta_0$ with a spare weight $e^{a_0|G|}$ on the connected output support. This uses the enlarged raw output exponent and the fact that all occupied bins meet the support within fixed range. If the sum of rooted trees up to height $n$ is $L_n$, the attachment factor is at most $\exp(C|G|L_n)$ by the exponential series for children. Hence $L_n\le2\eta$ inductively for $2C\eta<a_0$. The estimate rooted at a cell for mixed terms follows by starting at an incident entry. Disjoint failure labels preserve their full price. Shrink $\delta_0$ once to put the result inside the same raw input ball. This avoids a cost per possible partition of the whole contour.
3. **Physical equality.** At $z=1$ the [common-argument identity](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2982) restores the actual old arguments on every full configuration, with the old mandatory coefficient extracted. The central and contact copies cancel with identical arguments. Hence at this value the integrated polynomial for each slot selection is the true integral, independent of admissible anchors and with the endpoint gauge action. Restriction to bins and scalar compensation preserve that identity. This proves the induction needed in step 1. In particular the argument never assumes that a support truncation is gauge covariant or anchor independent. One can average the terminal closed densities under site gauges separately at every degree, which preserves their sum at one and contracts the first norm. Total size is additive, so keeping all individual input support labels gives the identical absolute bound.

At the fixed final stop, absolute exponentiation and extraction of all slots and actual failures cost a fixed constant, by the finite number of cells and slots. The scalar mass has the [fixed-stop lower bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2369) after removing the common volume constant. This bounds the series in first norm with the same weight, including on configurations with failures. Undoing the slot rescalings costs $\delta_0^{-\sum_{i\le j}m_i}\le \exp(C_X/a)$ by geometric summation towards the final mesh. Finally, if $D_{N\to j}$ is the product of the physical auxiliary divisors through the indicated mesh, the remaining prefactor is $s_{N,K} D_{N\to j}=s_{N,K}d_{N,K}/d_{j,K}$ in the notation of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1546). Its bound is $C_f\exp(C_X/a)$. This proves (1). No estimate of a bare divided insertion in ordinary second norm was used.

The fixed cube and history apply before any volume or selector limits. For an intermediate mesh in a fixed residue one may first take the cutoff upper limit and then decrease $a$. In particular no asserted convergence of a conditional expectation is used in (1).

## The normalised insertion at the intermediate mesh

There is a separate estimate for the actual conditional mean on that cube. Here take the unselected straight joint probability, with $V_j$ its output at $a=a_j$. Let $G_j=\mathbb E[I_K(X)\mid V_j]$ for the physically divided word. Use the full physical choices of real anchors. Expand the marked exponential at this mesh, before integrating any further. Write $G_{j,\mathcal P}$ for a term selecting the marked records $\mathcal P$ that cover all slots, including the exponential factorial for ordered selections. Set $d(\mathcal P)=\sum_{p\in\mathcal P}|A_p|$. On the [simultaneously sparse configurations](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube) one has
$$
 \sum_{\mathcal P:\ d(\mathcal P)\ge n}|G_{j,\mathcal P}(V_j)|
          \le C_f\exp\{C_X(1+j)^{13}/a-\kappa' n\}.                 \tag{2}
$$
The complement of these configurations has vanishing probability at fixed period. This second statement uses the local scalar comparison of [the reverse calculation](../../Working/YM4_Local_RG.md#removing-a-group-of-failures-in-an-auxiliary-comparison).

Indeed let $B$ be the actual failure set and $J$ the union of the failure labels on the selected marked records. Terms with repeated labels vanish, as do terms with labels outside $B$. In the notation of that comparison the ordinary scalar exponent cancels in the conditional mean. The scalar factor left for this selection is exactly
$$
                     \frac{F_{B\setminus J}(V_j)}{F_B(V_j)} .
$$
For the components $C$ joined at distance $10r_j$, $r_j=\lceil j^{24}\rceil$, let $t(J)$ count those meeting $J$. The [proof of the scalar coefficient estimate (3)](../../Working/YM4_Local_RG.md#removing-a-group-of-failures-in-an-auxiliary-comparison) gives
$$
          |F_{B\setminus J}/F_B|\le 3\exp(C j^{13}t(J)).
$$
To see this, keep the original components even when some of their labels are removed. In the partition expansion on $B\setminus J$ first specify all long records and finite corrections. In components hit by neither $J$ nor these records the whole short sum is $f_C$. Elsewhere the absolute short sum for the remaining subset is at most one. Divide by $\prod_C |f_C|$, charging $e^{Cj^{13}}$ once per affected component. For the long records and finite corrections the sum with this cost is at most $\exp(C|\Lambda|e^{-c r_j})$ by the traversal estimate there. The denominator is at least $(1-e^{-c r_j})\prod_C|f_C|$. This proves the claimed ratio without a positivity assumption on partial coefficients.

Each selected record has a connected support containing its labels. Following a doubled tree of this support shows that it meets at most $1+C|A_p|/r_j$ distinct components. Thus
$$
 j^{13} t(J)\le j^{13} m_j + C j^{-11}d(\mathcal P).
$$
The second term is absorbed by half the spare exponent of (A1). Summing the remaining marked norms with a positive support weight costs at most $\exp(C m_j)$ by the exponential series, since every marked record contains a slot. Restoring $s_{j,K}$ proves (2). Gauge averaging each closed term on this invariant event preserves the estimate and the physical sum.

For $n\ge\delta a^{-2}$ the right side of (2) is exponentially small in $a^{-2}$. On this event the same bound controls every pairing of this tail with an intermediate observer of first norm at most one. The ratio estimate also permits marking scalar components actually touched by the insertion. It does not count the entire independent scalar background as part of the insertion.

## Counting the links used by the scalar ratios too

On the same sparse event one can include the *actual link dependence* of the normalising ratios. There are gauge-invariant local readings $H_\alpha$ on the whole mesh with deterministic link supports $E_\alpha$, such that on that event $G_j=\sum_\alpha H_\alpha$ and
$$
 \sum_\alpha e^{\kappa'' |E_\alpha|/(1+j)^{120}}
                 \|H_\alpha\|_\infty
       \le C_f\exp(C_X(1+j)^{13}/a).                               \tag{3}
$$
The supremum in (3) can be taken on all fields using the local extensions below. This estimate counts links even if they occur only in decisions. In particular the sum of the terms reading $\delta a^{-2}$ or more links is bounded by
$$
    C_f\exp\{-c_\delta/[a^2(1+j)^{120}]\}
$$
at late meshes. The factor $(1+j)^{120}$ here is just the volume bound for a four-dimensional neighbourhood of radius $O((1+j)^{30})$.

To prove (3) work first with the signed product $P=\prod_C f_C$. Expand $F_{B\setminus J}/P$ by a choice $\mathcal L$ of long scalar records and finite corrections as above. Write $J_{\mathcal L}$ for their labels. The coefficient multiplying the product of those records is
$$
       \prod_{C:\, C\cap(J\cup J_{\mathcal L})\ne\varnothing}
          \frac{f_{C\setminus(J\cup J_{\mathcal L})}}{f_C},
$$
where the numerator denotes the short sum restricted to the indicated subset of the *original* component. All untouched factors have cancelled identically. In particular $F_B/P=1+R$ where the terms of $R$ require at least one long record or finite correction. The absolute sum for $R$ is at most $C|\Lambda|e^{-c r_j}$ by the same component charge as in (2). Use $\sum_{h\ge0}(-R)^h$ for the inverse. No sign of the individual short factors is needed.

For one term keep its selected record indices, including their label sets. Checking that they are actual failures and locating the components they hit takes only a ball of radius $O(j^{30})$ around each label. Indeed a sparse component has at most $O(j^3)$ labels and diameter $O(j^{27})$, and a further $10r_j$ suffices to certify the end of its exploration. The short sums read at most another $r_j$ beyond those components. Keep the entire short ratio as a single function. There is no sum over possible shapes of the discovered component. On other data set a term to zero if an exploration exceeds these budgets, if a needed denominator is below the stated bound in modulus, or if the stated short numerator bound fails. Local record evaluations may likewise be cut off at their individual bounds. For the component count use the separation of distinct completed components, or impose the same count locally. These conventions use only the enlarged supports. They agree with the original term on the sparse event.

If $l$ is the total connected size of all records selected in the marked product, long scalar products and inverse series, the enlarged link count is at most $C(1+j)^{120}l$. Read each real anchor at the physical field in the corresponding chart. Finite corrections are included with their actual supports. Spend a small additional part of the incidence exponents to pay $e^{c' l}$. For long scalar records this still leaves the bound $C|\Lambda| e^{-c r_j}$ with reduced $c$, and for finite corrections one retains exponential decay in the shortest period by using the spare support rate. Thus the inverse series costs at most two, the numerator scalar choices at most two times the charge for $J$, and the marked terms sum as in (2). This proves (3). Averaging a reading over site gauges uses only the sites at the ends of its links and preserves its supremum bound. The event is invariant, so averaging preserves the identity there.

For example, with $n=\lceil\delta a^{-2}\rceil$, the partial sum over $|E_\alpha|<n$ is a sum of functions each having no nontrivial Haar representation on any link outside its support. Its pointwise prediction error on the sparse event has the displayed bound. The statement concerns a particular expansion supplied by the insertion integration. Projecting the sum using Haar orthogonality and measuring the projection in the Wilson norm would be a different operation.

## Scope

Equation (1) is an absolute tail in a specified continuation of the integrated expansion. Equation (2) concerns the intermediate conditional density itself on a high-probability event. They need not give the same tail term by term. Neither replaces the measurement of the two microscopic sides by a function of $V_j$. A product of scalar density factors can depend on many cells even in the term with only bare marked slots. Inferring suppression of every dense function of the missing links in a conditional variance from these bounds would therefore be unjustified.
