# A common side observation at a logarithmic number of reached spacings

Work with the actual positive straight transitions of IV on the original periodic Wilson law. Use the sphere and the order of limits of [the positioned row](../10-Time-faces/YM4_Row_Insertion_Transfer.md), a bounded packet $F$ of fixed clearance and $f=P_{X_0}F$ under the selected law. Put $w=a_j(1+j)^{65}$, $j=K-o(K)$, with bounded step ratios in the mesh notation. Take a reached output $i$ with
$$
              C_0(1+\log K)^2\le w/a_i\le C_1(1+\log K)^2,
$$
where $C_0$ is sufficiently large and $C_1$ allows rounding. Thus $K-i=o(K)$ and $a_i K^b\to0$ for every fixed $b$. Use $O$ for any family of level-$i$ links in $|t|\le w/2$ at radial distance at least $6w$ from the sphere. Use raw links for this list. Use $L$ for the microscopic full-link observation at radial distance at least $5w$ in $|t|\le w$, with the cubical rounding of [the lift comparison](../03-Conditional-prediction/YM4_Missing_Link_Response.md). Let $S$ be the original two quotient sides.

The following is a joint comparison, with no multiplication of a single-site mismatch probability by the area. First take the unselected probability $\mu$ and keep $f$ as the same bounded function on the input. There is a model with these variables:

* The true entire blocked field $V_i$ with its unselected marginal.
* Independent Bernoulli marks at the finer and current grids, independent of $V_i$, with probabilities at most $\exp(-c(1+\log K)^2(a_i/a_k)^{1/2})$ at an output $k\ge i$.
* Additional independent seeds at grid positions. A table $D$ on the coordinates of $O$, equal to $V_i$ there except within $C(1+\log K)^2 a_i$ of a mark. In these exceptional neighbourhoods its values are functions of $V_i$, marks and seeds within $K^{62}a_i$ of the requested position. The rule defining which case is used depends only on marks.
* A bounded $g(V_i)$ using only $|t|\le K^{61}a_i$, which can be taken as the mean of $f$ on a local reverse draw of the zero row with unselected kernels.

With $\mathcal R$ denoting integrated squared prediction loss, the model satisfies
$$
        \mathcal R_\mu(f\mid S)\le\mathcal R_{\rm model}(g\mid D)+o(1).
                                                                   \tag{1}
$$
One may use the corresponding selected risk on the left at the expense of the fixed upper density bound multiplying the right side and the error. Moreover for the unselected law, the joint law of $(V_i,D)$ in the model can be realised up to $O(e^{-c K^{3/2}})$ in variation by a coupling of the actual forward history and a simulation of $D$ from $L$ alone, with $\mathbb E|f-g(V_i)|^2=o(1)$. The variation estimate includes arbitrarily precise real readings of all of $O$. The marks are auxiliary and must not be given to the predictor in (1).

## Forward law and constant probability of copying

Write $k^+$ for the next finer index. Use the uniform choice variables $\alpha$ of [the joint density (4)](../../Working/YM4_Local_RG.md#a-comparison-of-conditional-probabilities), independent at their respective owners before the chord draws. All local choices and masks are determined by the input and these seeds on fixed stencils. Use their shared values in two computations on different inputs, without assuming the actual decisions agree unless their arguments agree. The drift comparison in [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555) bounds the change of centre at one output by $C e^{-c b}$ whenever the input and the choice seeds agree in a ball of $b$ output units there. Fixed stencil enlargements are understood. One can evaluate a local centre by completing the other entries by a fixed rule outside this ball. This statement holds for arbitrary inputs, including mask decisions at ties.

In a first comparison change every true centre by using such a computation of radius $\lceil K^2\rceil$. At the last chord draw the log density changes by at most $C K e^{-cK^2}$ uniformly in the new link, by the exact squared chord formula and the bounded strength increments. The resulting path law including the uniform seeds is within $O(e^{-c' K^2})$ in variation of the true law, by the sum of the conditional errors over at most $e^{CK}$ draws. This intermediate change will be undone.

For the computation from the sides use instead radii in output units
$$
       b_k=\min\{\lceil K^2\rceil,
                  \lceil C_*(1+\log K)^2(a_i/a_k)^{1/2}\rceil\}.
$$
Starting with $O$ keep all input positions and seeds in these stencils successively back to the microscopic grid. The total input margin is at most $\sum_k C b_k a_k\le C'(1+\log K)^2a_i$ by the geometric ratios. Choose $C_0$ accordingly. Thus this second computation can use $L$ alone and fresh randomness. It gives one output array $\widehat V$ with locally computed centres, and uses true normalised chord laws around those centres. It need not be the restriction of the law of the entire true history.

Now couple the two computations. Use the same uniform choice seeds. Where $b_k<\lceil K^2\rceil$ place an independent mark with probability $p_k=e^{-c_2 b_k}$ at each required output link, with $c_2$ small. Where $b_k=\lceil K^2\rceil$ no marks are needed. A link is eligible to copy if all its earlier required input links at that step are declared equal, starting with all required microscopic links equal. Declare it equal if it is eligible and has no mark. These declarations use only the mark array. At an eligible link write $k_1,k_2$ for the normalised conditional densities of the first and second computations at their two centres. For $p_k>0$ one has
$$
                   k_2\ \ge\ (1-p_k) k_1
$$
pointwise by the bound $C K e^{-c b_k}$ on the log difference. For $p_k=0$ they coincide. First draw the entire first path independently of the marks. At a declared link copy its value. If eligible but marked, draw independently from $(k_2-(1-p_k)k_1)/p_k$. If ineligible use $k_2$ independently. All auxiliary draws are conditionally independent given their parameters and the history so far.

In step order conditional on both pasts and the new choice seeds, the first law is product $k_1$ and ignores the new marks. Integrating its draws and the new marks gives exactly product $k_2$ for the second path. Its marginal given the microscopic input therefore depends on that input through $L$ alone. Every undeclared final coordinate requires a mark in its backward stencils, in particular within the stated logarithmic margin. Keeping the noncopying kernels as functions of the first path uses at most $O(K^2a_i)$ additional distance for evaluating $k_1$. Even when $b_k=\lceil K^2\rceil$, ineligible links can occur through earlier declarations, and the rule then uses $k_2$ without a subtraction.

## Reversing the first path and locality of the mark rule

The preceding copying procedure, once conditioned on the first path and its choice seeds, is a probability kernel. Define it arbitrarily on any arguments for which the subtracted density would be invalid. Start that kernel on the **true** first path instead of the first comparison. This changes the joint law by at most $O(e^{-c' K^2})$ by contraction. Now generate the first path backwards from $V_i$ by [the local reverse construction](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables). The same comparison there includes the uniforms $\alpha$ since the one-step comparisons are explicitly for $(z,\alpha)$ and the restored gauges. Retain these coordinates in the chain rule. The sum of the one-step variation errors is $O(e^{-c K^{3/2}})$. Hence the joint law including the marks and copied array changes by at most that amount. The reverse seed dependencies have radius $C a_i K^{60}$, so all the noncopying rules have the asserted locality. At a declared site the output remains the actual coordinate of $V_i$. This is a local construction of the observation *conditional on the entire true $V_i$*. No claim that $V_i$ and independent marks supply an exact observation of the thinned array from $L$ has been made.

For clarity, the model yields the following factorisation on a region free of marks. Given $V_i$ and the marks, at declared sites the table's kernel is the point mass at the corresponding true value. All other outputs are joint functions of independent seeds in the indicated neighbourhoods. If a region has a $2K^{62}a_i$ margin free of marks, the joint observation kernel in this region and its complement is just the product of the exact coordinate readings in the region and a kernel having no further dependence on the varying interior coordinates. This follows by keeping all undeclared outputs together. It holds even on a continuum of possible outputs, using product point masses for the declared coordinates. One can apply the same fact with two conditional samples, keeping their marks in their respective integrations.

At any specified $K^{62}a_i$ neighbourhood the probability of a mark is smaller than every inverse power of $K$. Indeed the count at scale $k$ is at most $C K^{248}(a_i/a_k)^4$ and the sum with the displayed mark probabilities is dominated by the first few ratios. This estimate multiplies for disjoint neighbourhoods. In particular, among $K$ disjoint prescribed enlarged regions of any fixed polynomial size in $a_i$ units, the chance that every one contains a mark in at least one of two copies conditional on $D$ is $O_b(e^{-bK})$ for every $b$ after averaging over $D$. Assign the witnesses to the two marginal arrays and take the more frequent one. This estimate also holds for fixed additional observed coordinates in the disintegration by the same marginal argument.

## Prediction comparison

In the original joint law $f$ on the row is approximated by $g(V_i)$ in second norm. In the reverse simulation compare the zero row and one displaced by $2K^{61}a_i$ rounded to the microscopic grid. Conditional on $V_i$ they use disjoint seed sets. The mean squared difference of their $f$ readings is at most $C M^2 K^{61}a_i+O(M^2 e^{-c K^{3/2}})$ by the true time displacement estimate and the variation comparison. It dominates the integrated variance of the zero-row reading, hence proves the approximation on returning to the original joint law. The displacement bound in $\mu$ for this same selected $f$ uses only the fixed selector bounds. Here $M$ bounds the packet.

Apply the comparisons of the joint law to a bounded prediction table of $D$ in the model. Going back to the first comparison, its simulated input has a law given the microscopic configuration depending only on $L$. Replacing $g$ by $f$ costs $o(1)$ in its risk. The optimal prediction given $L$ is at least as good as a randomised prediction from $L$. Finally the lift exchange of [the missing-link calculation](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides) applies in $\mu$ for this $f$ by first using its full quotient-band approximation as in [the Core side comparison](../05-Core/YM4_Core_Side_Transport.md#comparison-with-the-observed-sides-at-a-prescribed-sphere). It gives $\mathcal R_\mu(f\mid S)\le\mathcal R_\mu(f\mid L)+o(1)$. This proves (1).

The observation geometry here has time thickness comparable with the missing width. The comparison localises the exceptions to exact readings of the true blocked field. It does not use a long time interval to disintegrate the angle variables.
