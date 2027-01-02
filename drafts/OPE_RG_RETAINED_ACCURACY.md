# Retained polynomial representatives with prescribed accuracy

Here we need the error of replacing an ordinary field by a function on a retained grid to be smaller than a prescribed power of the mesh. A bound at the original dimension of the field need not give the required power. We use two different dimension bounds in the **same** marked history. The large bound is used only between the retained grid and a second grid still resolving the positions. All changes of representatives are taken before integrating to the original probability.

## 1. The estimate

Write $s_j=L^{-j}$, $M=L^{m_0}$ and fix a native time $a>0$ in the positive half of a periodic reflection space. Use a fixed finite collection of ordinary polynomial labels of P with weight bounds $d_A$. Choose fixed $p_A>d_A+1/8$ for each of them. Let $b=b(j)$ be a compatible grid index with $b\to\infty$, $b=o(j)$. Take a bounded number of positions on the $b$ grid in the half, with fixed positive margins to the mirrors and pair distances in $b$ units tending uniformly to infinity. A finer compatible $b$ of the same order can be used to place the positions. We allow the positions to vary with $j$.

**Proposition.** For any fixed $P>0$ there are gauge invariant polynomials $A^{[P]}_{j,K}$ of the retained links at grid $j$, each on a fixed finite stencil about its centre, with
$$
                    \|A^{[P]}_{j,K}\|_\infty\leq C_P L^{p_A j}\; .
 \tag{1}
$$
Use the actual straight kernel law at cutoff $K$. If $X_K$ denotes a product of the stated microscopic fields and $X^{[P]}_{j,K}$ the product of their replacements, then
$$
 \limsup_{K\to\infty}
      \big\|[X_K]-[\widehat X^{[P]}_{j,K}]\big\|_{*,K,T}
                              \leq C_{P,T}L^{-Pj}\; .
 \tag{2}
$$
The hat is conditional expectation given the original field. First fix $j$, then take late cutoffs. The constants are uniform in the placements with the indicated bounds for sufficiently large $j$. Coefficients can depend on $b,j,K$ and the label. A single choice works for the whole set of positions at that $b,j$ by translation through retained vertices. The stencil and constants can depend on $P$. The exponents $p_A$ need not grow with $P$. No convergence in the uniform link norm of the difference in (2) is claimed.

## 2. From the microscopic grid down to the retained grid

Resolve the signed-permutation convention and finite lower-weight changes of basis first. By [P, lines 1996–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1996) any fixed label through $d_A$ is a bounded combination of its full calibrated column through that bound. Use P's controls at $d_A$ on the isolated microscopic history down to $j$. By [P, equation (P3)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1393), the level norm of the cover single $F_A$ there, and its earlier units at $d$ ordinary steps above $j$, are bounded respectively by
$$
        U_A=C_A L^{p_A j}\;,\qquad C_A' R_A^d U_A\; .
 \tag{3}
$$
The finite set of preliminary ratios at the microscopic cutoff is absorbed in the constants. Positions at the $b$ grid are retained vertices at all intervening grids. There is no growing translation word in (3).

Now fix a larger weight $D$ and change the **subsequent linear controls** to those of P through $D$. This does not change $F_A$ or the probability law up to $j$. Use the same straight block and scalar history. The ordinary ladder levels use the common radii and support exponents of I. A change of their finitely many positive weights has a fixed equivalence constant. Alternatively sum the old ordinary levels at the common weak bottom level with its spare norm margin, leaving the mandatory part at the bottom. The total on passing data is invariant and auxiliary independent. Bound the new finite jet norms by [P, lines 679–687](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L679) with the new fixed orders. Thus in the new norms $F_A$ costs $C_D U_A$. This is the place where using the high-weight microscopic inverse all the way to the starting grid could incorrectly replace $p_A$ in (3) by a number of order $D$.

## 3. Matching in the opposite direction

Use as reference section at grid $j$ the finite polynomials $J_{\rm aux}$ of [P, line 1165](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1165) for weight $D$. They can be chosen with the prescribed pure jets and bounded starting slope. This time the input to be fitted is the microscopic row **already propagated** to $j$, and the fitting family is made of functions of the retained links. Only the direction of matching has changed. Grid $j$ and the whole following interval are past the switch at sufficiently late cutoff.

Number steps from $j$ to $b$ by $i=0,\ldots,k$, $k=(j-b)/m_0$. Take
$$
       a_1=M^{-D-1/4}\;,\qquad b_1=M^{D+1/8}\;,\qquad a_1 b_1<1\; .
$$
Write $S_i$ for the propagated section with $\pi S_i=1$, $D_i=\pi T_i S_i$, and decompose the trajectory of $F_A$ into $S_i p_i+e_i$. By [P, lines 1093–1111](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1093) the transverse component has bound $C_D U_A a_1^i$ and $\|D_i^{-1}\|\leq b_1$. Fit the final reading $p_k$ by starting with $J_{\rm aux}v$ where $v=(D_{k-1}\cdots D_0)^{-1}p_k$. Put
$$
                          A^{[P]}_{j,K}=J_{\rm aux}v\; .
$$
The numerical column $v$ is obtained on the cover, before sampling the links in this observable. We do not estimate it by multiplying the separate bounds on the product inverse and the end reading.

For the difference of the two sources the physical part $d_i$ has $d_k=0$ and the transverse part is still $e_i$. Back substitution gives
$$
 d_i=-\sum_{r=i}^{k-1}D_i^{-1}\cdots D_r^{-1}\pi T_r e_r\;,\qquad
 |d_i|\leq C_D U_A a_1^i\,\frac{b_1}{1-a_1b_1}\; .
 \tag{4}
$$
In particular $v=p_0-d_0$ has size at most $C_D U_A$. The section is in a fixed finite span of polynomials on a fixed stencil. All real links are compact, so this proves (1). The same estimate applies in the required starting charts. The difference at $i$ has full level norm at most $C_D U_A a_1^i$, by the fixed equivalences of P. These estimates allow a constant compensating term in $v$ even when the original label is centred.

## 4. Simultaneous differences on the actual quotient

For a finite set of slots, let $E_A$ denote the microscopic insertion minus the retained one at that position. Use one variable per position. Do not multiply its two alternatives. In the product difference use
$$
       \prod_i A_i-\prod_i(A_i-E_i)
        =\sum_{\varnothing\ne J\subset\{1,\ldots,m\}}
             (-1)^{|J|+1}\prod_{i\in J} E_i\prod_{k\notin J} A_k\; .
 \tag{5}
$$
Here the $A_i$ are the original fields. Consequently every term of the Gram square has at least two difference slots, one in each half. Other slots are **original** fields and can keep their low-weight rules. No separate high-weight propagation estimate on a large retained polynomial is needed.

Within each half the backward regions of retained slots at $j$ are disjoint at late $j$ because $b=o(j)$ and the radius is $O_M(s_j(1+\log(2+j))^2)$ by [P, lines 368–373](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L368). Across the mirror there is a fixed physical gap. Hence the expectation with the retained variables in the square is exactly the one with the pullback in (2). This permits the selection algebra of (5). At steps preceding $j$ an introduced retained slot can depend on the earlier noise only in its backward region, which misses the differentiated links of all earlier controls at the other positions. At the slot's own position its two alternatives never occur together. From $j$ to $b$ the stencils of simultaneous controls, including those at $D$, are disjoint when required since distances in end units tend to infinity. The latest-noise identity of [P, lines 990–1002](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L990) therefore removes the adjustments in the final expectation. We do no further marked adjustments after $b$.

For a difference use units at $b$ of $t_A=U_A a_1^k$. For an unchanged original slot use $t_A=U_A$. At $d$ steps above $b$ take $C R^d t_A$ with one fixed $R$ larger than $a_1^{-1}$ and the earlier ratios in (3). These units cover (4). At $j$ even the individual alternatives fit because $R^k a_1^k\geq1$. Any initial mixed terms built before $j$ are retained. In normalised units the discrepancy and joint estimates can be seen directly from [P, lines 797–813](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L797). Write $D_b$ for the minimum separation and period at $b$ in cells. At depth $d$ the lower distance is $M^d D_b$. Moving down one step, the normalisation change costs at most $R^{2m}$, and a joint term has a spare path factor $e^{-c M^{d-1}D_b}$. A single discrepancy satisfies the inhomogeneous bound $u_{d-1}\leq C R(u_d+e^{-c M^{d-1}D_b})$. The geometric convolution is bounded at $d=0$. At $j$ the factor $\exp(-c M^kD_b)$ from a pre-existing joint term absorbs even $\exp(C_D j)$, since $b=o(j)$. The single discrepancy across that switch is treated by the same calculation with the period. This proves bounded normalised rows at $b$, with constants independent of $b$. It uses the actual scalar finite corrections. An arbitrary row with a nonempty failure set has not been divided by the corresponding scalar coefficient.

There is still a volume issue. Taking a terminal absolute mass bound directly at $b$ would involve order $(T L^b)^4$ sites. Instead continue with the raw marked updates to a **fixed** sufficiently fine common end $f$. There need be no separation at these steps. As in [the bounded-slot estimate](OPE_RG_SEPARATED_PATCHES.md#3-blocking-unseparated-scalar-slots), enlarge every unit by a fixed factor per step. At most $2m$ labels can meet at one owner. The zero-displacement substitution costs a constant at the stored rate and the remaining logarithm is bounded by the absolute marked expansion on the interior incidence ball. The scalar compensation has fixed cost at the stored price. Thus the extra loss for all the slots is $L^{C_D b}$ after changing constants. At $f$ take the finite exponential with the actual failure extraction and the original denominator, with cost depending on $T,f$ only. This calculation avoids using a fixed-position estimate with an unspecified constant as the positions move.

Taking the square root and using (5), the error in (2) is bounded by
$$
 C_{T,D}L^{C_D b}\Big(\prod_{i=1}^m U_{A_i}\Big)a_1^k
   \leq C'_{T,D}
      L^{(\sum_i p_{A_i}-D-1/4)j+(C_D+D+1/4)b}\; .
 \tag{6}
$$
Choose $D>P+\sum_i p_{A_i}+1$. Since $D$ is now fixed, $b=o(j)$ absorbs its $b$-dependent cost. This proves (2). $\square$

In particular for a fixed pair at distances between $c/j$ and $C/j$, placed at vertices of a mesh of order $j^{-2}$, choose $b=2\log_L j+O(1)$ in the common progression, fine enough to retain the vertices. Then $D_b$ is at least a constant times $j$. The same calculation applies to a finite, grid-dependent linear combination by the triangle inequality **after** (6). If its absolute coefficient sum is at most $C L^{\lambda j}$, choose $P$ larger by $\lambda$. The power cost in (1) for each single is unchanged. The [two-patch calculation](OPE_RG_LOG_DISTANCE.md) uses exactly this choice.
