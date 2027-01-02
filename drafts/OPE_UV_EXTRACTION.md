# Extracting the Wilson factors in the growing reflected array

We give the estimate used in [the joint ultraviolet calculation, Section 4](OPE_UV_MOMENTS.md#4-joint-estimates-before-the-last-integration). There are two large parameters in the coefficient extraction. There are $O(h)$ patterns, and a contour in one pattern has $O(h^4)$ terminal bonds. A fixed loss on **every unused bond** could exceed the gain for joining different contours. We give a bound on the entire sum over unused bonds in a partially filled cycle.

Use the scalar history, the slots and the projective norms of [I, lines 3240–3255](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3240). Take the joint logarithm of [P, Section 19.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2574). We use its incidence estimate before extracting the final coefficient. We also use the Taylor and passing-field bounds of [P, lines 2934–2948](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2934). These are inputs concerning the marked calculation. The purpose of the argument below is to pass from those inputs to an estimate on the completed scalar observable.

## 1. The estimate at a fixed terminal field

Write $h=\log p$, $R\asymp h^4$ and $m\asymp h$ as in the joint calculation. Fix one monomial in the translation averages, with at most $k$ polynomial insertions and cycles in any one cell. The number of scalar point slots is $j\leq km$ and the total number of bond slots is $n\leq C mR$. An empty selection contributes one. Work on the retained, completely passing part of the shortened quotient, with its actual unmarked density already factored out. Divide the point slots by their terminal units. For now use the quotient open divisions. Write $H_D$ for the summed coefficient of the nonempty slot set $D$ in the remaining logarithm at this field, with no failure label. Unless explicitly stated otherwise the norm on an open coefficient is the projective operator norm used inside the closed contraction in I.

Each point is an object, as is each entire contour. Call $D$ a joining set if it meets at least two objects. For all other sets, distinguish the singletons and the sets of size at least two within one contour. Put
$$
 \begin{aligned}
 E&=\sum_{\text{bond slots }e}(\|H_{\{e\}}\|-1)_+\;,\\
 B&=\sum_{\substack{|D|\geq2\\D\text{ in one contour}}}\|H_D\|\;,\\
 J&=\sum_{D\text{ joining}}\|H_D\|\; .
 \end{aligned}
$$
Let $C_{\rm pt}\geq1$ bound the modulus of an individual point singleton in divided units. These sums majorise a prescribed extraction in which all slots of each selected object must be filled. The absolute contribution from fillings containing a joining set is at most
$$
 C_{\rm pt}^{\,j} e^{E+B}(e^J-1)
       \leq C_{\rm pt}^{\,j} J e^{E+B+J}\; .
 \tag{1}
$$
If no joining set is used, the value is exactly the product of the separate completed object coefficients.

**Proof.** Extract the coefficient of the full slot set from the exponential of the logarithm. Overlapping sets vanish and each unordered partition occurs once, since the orderings cancel the factorial. The joins and final trace cost at most one in the projective norms. First choose the family of disjoint joining sets, then disjoint non-singleton sets internal to contours. Every unoccupied slot now has a unique singleton fill. The product of the norms of those singletons is at most $C_{\rm pt}^{\,j}e^E$, for every choice of occupied slots. Enlarge the positive majorant by dropping disjointness for the two chosen families after charging the singleton product. The sums over subsets are bounded by $e^B$ and $e^J-1$, respectively. This proves (1). With no joining set, partitions split independently over objects. This factorisation holds at a given terminal field before taking the common integral. $\square$

The placement of the norm is material. In $E$ one first takes the **sum at the specified singleton** and only then the norm. The partition identity applies to these summed coefficients by multilinearity and absolute convergence at each incidence. A sum of the absolute norms of the individual records representing a singleton need not be $1+o(1)$. There is no positivity assumption on the character.

## 2. Obtaining the three bounds in one frame per contour

We claim, in the units just specified, that for some positive $c,\eta$ and fixed $C_A$,
$$
 \begin{aligned}
 C_{\rm pt}&\leq C\;,\\
 E+B&\leq C n\big(g h^{C_A}+p^{-\eta}+e^{-c h^{10}}\big)\;,\\
 J&\leq C(n+j)\exp(Cj-cR)\; .
 \end{aligned}
 \tag{2}
$$
The first estimate follows from the scaled point incidence bound. For the last, sum the spare-exponent bound for a connecting support at a specified slot over the $n+j$ possibilities. At depth $i$ the lower separation is $cM^i R$ in the corresponding grid units. A point variable can change its unit by a bounded factor $R_0$ at a step. Even using the full product over all points costs at most $\exp(j\log R_0)$ at that step. Since $j=O(h)$, the mixed terms stay in the small ball at the next step. This is the stepwise estimate of [P, line 2601](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2601) with the pure point part of [P, lines 797–812](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L797). It does not accumulate a factor $\exp(Cj)$ for every step on a path of unbounded depth. The distance estimate is applied afresh to the connected support retained in each such term.

For the middle line put $l=h^{10}$ and take the shortened period $N\gg l$, as in the joint calculation. The retained energy bound implies plaquette defects at most $C g h^{A/2}$. Use a contractible box containing the contour and its $3l$ neighbourhood. A coordinate tree in that box gives link logs bounded by $C(l+R)^2 g h^{A/2}$, by filling each tree loop. This tends to zero. Use a genuine site transformation on the quotient, extending it arbitrarily outside the box. The passing masks are unchanged. The regular **summed** logarithm at fixed slot set is covariant on passing fields by [I, line 3255](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3255). Endpoint actions are isometries for the projective norm. Thus one may estimate each internal contour sum in its own such frame. The contractions in the actual integral still use one field.

In this frame form a comparison field equal to the gauged field in the $2l$ neighbourhood and equal to identity beyond it, setting the crossing links to identity if necessary. All its link logs have size at most $C g h^{C_A}$. It is passing, including at the artificial boundary. Choose agreeing active anchors near the contour. Every record with determining size less than $l$ through a contour slot is the same at the two fields. The sum of the longer records through that slot, at either field, costs $C e^{-c l}$ by the support exponent of [I, line 3251](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3251). All decision neighbourhoods are included in that determining size. This comparison uses the covariant whole sum before estimating its tail. It does not require gauge covariance of a truncated logarithm.

At the comparison field we may use a uniform small link chart at identity. The singleton value there differs from identity by at most $C g h^{C_A}$ by the identity normalisation and the analytic variation bound in P. At identity the summed norms of the non-singletons through that slot cost $C p^{-\eta}$. Their variation costs at most $C g h^{C_A}$ by Cauchy's estimate in the common smaller chart and summation at that slot. In applying the variation estimate, restrict the logarithm to the given contour by deleting the other slots. This is the exact selection property of [P, line 2944](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2944). One can work on the actual quotient, or compare with the cover field agreeing on this box by the period estimate below. This proves (2).

## 3. Divisions and the summation over cells

The local comparison for one bin or two neighbours in [I, lines 3397–3405](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397) suffices to compare their **numerical** divisions. The total log error is bounded by $C n e^{-cN}$, since at depth $i$ one has at most $C n M^i$ bins and period comparable to $M^iN$. Use the resulting ratio once on each fully selected cycle.

For the internal coefficients of a single cycle restrict to its preimage and use the reduced-rate comparison of [P, line 2979](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2979). Here the ratio of the preimage diameter to the period is $O(R/N)$ throughout. In the comparison at that grid the bounds before extraction are at a specified incidence. Even if one estimates the finite extraction by counting every partition, the loss for the entire array is at most $\exp(C(n+j)\log(2+n+j))$. It is absorbed by $e^{-cN}$, since $N\gg h^{10}$. The same crude factor is admissible for an individually discarded tail of size $l$. Neither of these comparisons uses a factor $e^{-cR}$ to absorb the partition count.

In contrast, (1)–(2) bound the error for joining distinct objects by $\exp(C h-c'R)$ after decreasing the positive exponent. Here $n=O(h^5)$, $E+B=o(1)$ and $J=o(1)$. A point unit, a fixed power of $g^{-1}$, or a polynomial in $R$ costs at most $\exp(C h)$ per object. The reciprocal flat **reading after auxiliary division** costs at most two for large $p$ by [P, line 2948](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2948). No reciprocal unrenormalised Wilson mean is estimated in isolation. Any fixed finite number of alternatives per object with these coefficients costs at most $\exp(C h^2)$ in the $m$ cells. This includes the higher contour differences in [the Wilson expansion](OPE_UV_SINGLE_LOOPS.md). The translation averages have absolute weight one. Hence the integrated error on the retained region with the original positive scalar probability is bounded by
$$
 \exp(C h^2-c'R)\leq \exp(-c''h^4)\; .
 \tag{3}
$$
Its $m$th root tends to zero. Absolute bounds for the subregion of large return energy inside this region can use the same calculation with the condition of at least one joining set dropped. This costs at most $\exp(C h^2)$, which fits the return cut at $h^3$. Outside the retained region the coarser count is paid for by the large energy or the mandatory failure price, as in [the joint calculation](OPE_UV_MOMENTS.md#4-joint-estimates-before-the-last-integration).

The gain in (3) is at the step removing connections between different objects in the terminal logarithm. The surviving product is still integrated in a single conditional Gaussian with its return constraints. The estimate alone does not bound the error of the final OPE at large weight.
