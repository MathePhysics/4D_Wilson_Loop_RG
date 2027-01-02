# Local terms in the source derivative at fixed orientation

Use the [two-source action and its notation](../08-Currents-and-forces/YM4_Two_Source_Action.md). This estimate applies to a response written directly on $D=(T,U)$ with the real near-width array $U$. There is no need to represent each transport by a function of a single fine row. Write $i$ for the reached index at which $w/a_i\asymp(\log i)^2$. All outer parameters and the bounded restart are fixed in the cutoff estimates.

Fix a sufficiently small $\gamma>0$ and put $d_i=\lfloor\exp(\gamma(\log i)^2)\rfloor$. Say that a table has order at most $d_i$ if it is a finite sum of terms each using data in at most $d_i$ spatial regions of diameter $w$. Count the locations of the side links, copied end links and columns used by the term, including any used by its coefficients. A column or end path can be assigned to its root, since its length in physical units is $O(w)$. A bounded multiple of the region diameter only changes constants. No restriction is placed on the number of terms, how their supports intersect, the number of links within a region, or the individual coefficient sizes. The bound on the table is required on all input arrays, including combinations off the typical set.

For each fixed $M'$,
$$
 \sup_{\operatorname{order}(\Phi)\le d_i,\ |\Phi|\le M'}
 \left[2\operatorname{Re}\mathbb E(\bar F\Phi(D))
                -\mathbb E|\Phi(D)|^2-\|P_S f\|_2^2\right]\le o(1).    \tag{1}
$$
Consequently, with the infimum over the same class,
$$
 \boxed{\displaystyle
   \|(P_D-P_T)f\|_2^2
            \le \inf_\Phi\|m_{+,D}-\Phi(D)\|_2^2+o(1).}               \tag{2}
$$
This treats actual conditional means in probability second norm. In particular a sum of local terms in the log derivative that is uniformly bounded **as a sum** cannot by itself give a positive gain, even for a sum over the entire sphere. This permits arbitrary local amplification and cancellation as long as the stated bound on the resulting table holds. An approximation by such tables must still be proved to infer the vanishing of the whole orientation term.

## Choosing the side copies

Use the latitude in the [common-proposal construction](YM4_Frame_Synchronisation.md#a-side-measurement-of-the-adjoint-transport) to make the copied end links by a single spatially local computation at every step. More precisely at the step producing mesh $a_k$, $k\ge i$, use a radius
$$
                   r_k=c_* w(a_k/a_i)^{1/2}
$$
in physical units. Take $c_*$ small enough that the sum of the radii and fixed stencil allowances is below $w/4$. Compute each output centre from the incoming array inside this radius with an exterior completion, keeping the same local choices and proposal lists at the corresponding positions. A fixed completion suffices, or use independent Haar completions. Use the same prescription on overlaps, indexed by output site and step. An optional common site gauge randomisation on the microscopic input followed by undoing the induced gauges at the output preserves the estimates and joint covariance.

For $k\ge i$ the radii in lattice units dominate the local decision radii. The [drift estimate of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701) gives, for a common input, a per-link conditional mismatch probability bounded by
$$
                 p_k=C(1+k)\exp[-c w/\sqrt{a_i a_k}].             \tag{3}
$$
Condition here on the local choices and completions **before** the final chord draws. Agreement of the masks near the output and the weighted comparison suffice. The same Haar proposals achieve the one-link variation bound up to a constant as in [the overlapping-cover argument](../../Working/YM4_History_RG.md#an-overlapping-cover-without-a-spatial-separation-hypothesis). For a single end target, sum (3) over its backward neighbourhoods with at most $C(1+w/a_k)^4$ sites per step, by considering first mismatches. The resulting error is $C e^{-c'(\log i)^2}$. The joint first-mismatch argument for disjoint patches is unchanged. Thus this is an allowed implementation of the side copies. It uses only inputs in the specified raw side complex $L_0$ at the ends. In particular it still gives $\|P_T f-P_S f\|_2=o(1)$. The $U$ part of the true observation is left unchanged.

## Product comparison at a blocking step

For a product of arbitrary coordinate laws, let $H$ be bounded by $B$ and a sum of terms each involving at most $d$ coordinates. Suppose two product probabilities have marginal variation distances at most $p$ in the supremum-over-events convention. Then
$$
                 |\mathbb E_1 H-\mathbb E_2 H|\le 4 B d^2 p.      \tag{4}
$$
Indeed split each pair of marginals into a common measure of mass $1-p$ and two remainders of mass $p$. Normalise the common parts and remainders (the trivial endpoints follow directly). Interpolate the common parts to the first set of remainders with the same scalar $t\in[0,1]$ in each factor. The resulting expectation is a polynomial of degree at most $d$, bounded by $B$ throughout the interval. The polynomial Markov inequality on $[0,1]$ bounds its derivative by $2Bd^2$. Compare $t=p$ to zero and repeat with the second remainders. For complex tables take the real part in the phase of the difference. This argument also allows singular joint laws within one coordinate.

Apply (4) by replacing the steps for the true column computation starting at the output $i$ and proceeding towards the finer input. The copies used in $T$ are always computed by the local rules just specified. At a replacement step condition on all incoming fields, preparations and completions of that step. Fix also the independent seeds of the subsequent, already localised steps. At each link group the output of the column computation with the output of the side-copy computation using the same proposals. These pairs are independent across links under this conditioning. The two alternatives for the column computation use the *same* input. Coupling by the same proposals changes a pair with probability at most $p_k$ since its side-copy coordinate does not change. This works even if the two outputs sometimes coincide exactly.

A region in the table uses at most $C(1+w/a_k)^4$ positions of this step by locality of all steps between $k$ and $i$. The direct microscopic inputs to $T$ and the source $F$ have already been held fixed. Apply (4) to the linear term in the payoff and its square term with
$$
                 d\le 2 C d_i (1+w/a_k)^4.
$$
With $D'$ the resulting fully local version of $D$, the difference of the two payoffs is bounded by
$$
 C(M+M')^2d_i^2
       \sum_{k\ge i}(1+w/a_k)^8 p_k
       \le C'(M+M')^2d_i^2 e^{-c'(\log i)^2}=o(1).                 \tag{5}
$$
The sum uses geometric mesh ratios. Choose $2\gamma<c'$. In particular a uniform comparison of all column arrays in variation is unnecessary here. A union bound over their number at this radius would not give (5).

## Removing local parts with the actual sides held fixed

For fixed seeds $\Phi(D')$ is a table on the following microscopic coordinates: the quotient links in $|t|\le2w$ supplied by $S$, and raw links in $|t|\le w$ (including those of $L_0$). Enlarge the domain by using a raw coordinate throughout the inner time interval and the quotient coordinates in the rest. A term reads at most $C d_i$ spatial regions of diameter $w$, by the total backward range. All auxiliary random bits can be kept fixed in counting supports. The pointwise bound is unchanged.

Use [the signed interpolation](../09-Boundary-inequalities/YM4_Response_Cancellation.md) with the same offsets. In forming the unavailable sets count a raw link as unavailable unless its translate lies in the raw side complex $L_0$. This changes only the constant in the offset count, by using a thicker spatial neighbourhood of the sphere. Count a quotient link as unavailable unless its translate lies in $S$. For each nonempty set of offsets the corresponding table after translation is therefore a bounded function of $S,L_0$ and independent seeds. Its payoff is at most $\|P_S f\|_2^2+o(1)$ by the [side lift comparison](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides), the short-interval estimate and the uniform translation bound. One may integrate over independent seeds before applying each of the two translation bounds.

The interpolation cancels both the linear and the square term exactly since $2C q d_i<d$ at late cutoff in the notation of the signed interpolation. Indeed $q=O(K)$, $d=h^{-1/2+o(1)}$, and $i\asymp K$ on the chosen diagonal. This bounds the payoff of $\Phi(D')$ by the side payoff up to $o(1)$. Apply (5) to return to the true array. This proves (1). Finally the exact payoff deficit relative to the optimum on $D$ is $\|m_{+,D}-\Phi(D)\|_2^2$, and $\|m_{+,D}\|_2^2-\|P_S f\|_2^2=\|(P_D-P_T)f\|_2^2+o(1)$ by [the two-source identity](../08-Currents-and-forces/YM4_Two_Source_Action.md). This gives (2).

The bounds apply to the bounded restart before removing its approximation. They do not assert that the log derivative as a function of all boundary arguments is of low order. In particular, arbitrary dependence on all side links in a coefficient must be counted. The argument does not suppress the mixed source term at fixed orientation by controlling the orientation part alone.
