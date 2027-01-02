# Fixed numbers of placements with coalescing alternatives

The [finite-family ultraviolet argument](OPE_UV_FINITE_FAMILIES.md#3-the-full-product-gram-matrix) uses independence of the free elementary waves at a fixed finite set of separated points. Its direct Gram lower bound degenerates if two positions from **different alternatives** approach one another. For positions on a common time axis we can remove this restriction. The right basis consists of divided differences of entire physical fields. Their limits include the physical time derivatives.

This is a pure point argument. It uses the proposed comparison at increasing reflected margins in [Sections 2–3 of the margin note](OPE_MARGIN_TRANSFER.md#2-comparing-with-the-last-gaussian-on-a-longer-time-interval), the output-independent power in its [equation (11)](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index), and the [fixed-window point limits](OPE_UV_MOMENTS.md#7-removing-the-rounding-for-point-fields). In particular the extension below is conditional on those estimates. We do not differentiate an estimate for the cutoff error to obtain a bound on a difference quotient.

## 1. A relative estimate with arbitrary coefficients

Fix $a>0$, $L>1$ as in P, scale $r=L^{-q}$, a maximum input weight $d$, a finite number $J$ of distinct available positions, and $C,c>0$. All positions have spatial part zero and times $a+r u_i$ with $0\leq u_i\leq C$. Form any finite linear combination $v$ of products of ordinary labels of weight at most $d$ there, subject to one restriction. Within each product different nonempty slots must have $|u_i-u_k|\geq c$. Between slots which never appear together there is no lower bound at all. Equal positions are combined into a single available position. The constant and products with omitted positions are included. The labels, displacements and coefficients may vary with $q$.

Let $P_D(a)$ project onto the ordinary single fields at $ae_0$ through weight $D$. For every $N>0$ there are a fixed finite $D_N$ and $C_N$ such that for all sufficiently large $q$,
$$
             \boxed{\displaystyle
       \|(1-P_{D_N}(a))v\|\leq C_N r^N\|v\|\; .}
 \tag{1}
$$
There is no norm of the coefficients on the right. The uniformity is over the **whole** indicated span at each geometry. No bound uniform in $J$ will be obtained.

## 2. A basis compatible with physical time differentiation

At the free limit use the algebra of ordinary invariant Wick labels in Maxwell jets, retaining all translation descendants. Write $\partial$ for differentiation of a whole label in coordinate time and $W_h$ for the exact homogeneous weight-$h$ space. Differentiation maps $W_h$ into $W_{h+1}$ and is injective on $W_h$ for $h>0$. In fact a nonzero homogeneous label of positive weight has a reflected norm squared equal to $c_h t^{-2h}$ at time $t$ with $c_h>0$, by the [free Gram calculation of P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1923). If its derivative were zero the translated vector would be constant on the positive time axis, contrary to that formula.

Choose in each positive weight a basis of a complement of $\partial W_{h-1}$ in $W_h$. Call its elements $P$. By induction the vectors $\partial^kP$ with $w(P)+k\leq d$, together with one, form a basis through $d$. The same construction can be carried out once up to any larger fixed order needed below. It allows mixtures of the ordinary polynomial degrees within a weight.

For a chosen $P$ take the physical scaling label $F_{P,q}=Z_q^{[w(P)]}(P)$ of [the joint limit](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). Put
$$
             F_{P,q,k}=(r\partial_0^{\rm phys})^k F_{P,q}\; .
$$
Here the derivative is the one in [P, lines 2042–2057](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042). It belongs to the ordinary filtration through $w(P)+k$ including all lower terms. In scaling coordinates through any fixed $D\geq w(P)+k$, the coefficient vector of $F_{P,q,k}$ converges to that of $\partial^k P$.

To verify this, pair the translated vector of $F_{P,q}$ at $r(1+z)e_0$ against all the scaling columns at $re_0$ through $D$, with the latter reflected. For $|z|<1/2$ the former vector is the semigroup at $r(1/2+z)$ on its vector at $r/2$. Its norm is bounded uniformly by the fixed-window two-point limit at $r/2$. On the real interval the pairings converge to the free pairings by the mixed fixed-column limit. Holomorphy and compact convergence on smaller discs therefore give convergence of the derivatives at zero. The same derivatives of the free pairings are those of the translated Wick label. Invert the Gram matrix at $re_0$, whose inverse is bounded and converges by positivity of the free matrix. This proves the assertion. In particular through weight $d$ the physical columns $1,F_{P,q,k}$ are a basis at large $q$. For any fixed number of further derivatives their coordinates in a correspondingly larger scaling basis are bounded, with the stated limits. This step does not use a rate of convergence of the derivatives.

## 3. Regrouping the alternative positions

It suffices at first to work on a sequence with a constant number of available positions and with every $u_i$ convergent, after ordering the distinct nodes. Partition the nodes according to equality of their limits. Distinct groups remain a fixed positive distance apart in scaled units along this sequence. No product in the hypothesis can use two positions in one group for large $q$. Enlarge the space under consideration to the tensor product of all group choices, with at most one nonconstant slot per group. In a group the local possibilities are one and any of the columns of Section 2 at any node.

For a generator $P$ and a group of $l$ nodes list each of those nodes $d-w(P)+1$ times in nondecreasing order, obtaining $v_0,\ldots,v_{b-1}$ with $b=l(d-w(P)+1)$. For $0\leq k<b$ use the Newton divided differences as columns for this generator,
$$
              [v_0,\ldots,v_k]\,F_{P,q}\; .
 \tag{2}
$$
The variable of the difference is the scaled displacement $u$. Thus a repeated node uses the corresponding physical derivative with its power of $r$ and Taylor factorial. The relation between (2) and all the values and derivatives listed for $P$ is invertible at every such configuration. For example, the Hermite interpolation polynomial of degree below $b$ is uniquely determined by the prescribed values and derivatives since a polynomial with all those zeros is divisible by $\prod_{i=0}^{b-1}(u-v_i)$. The Newton formula gives the same polynomial with coefficients (2). This change can be very ill-conditioned in the original positions. We use only equality of the spans.

The important bound uses the integral formula for a divided difference. In any product with the other groups fixed, let $f(u)$ be its Hilbert vector with this one label at $r(s+u)e_0$ for $s\geq1$. For $k>0$ put $t_0=1-\sum_{i=1}^k t_i$. Then
$$
 [v_0,\ldots,v_k]f
       = \int_{\substack{t_i\geq0\\\sum_{i=1}^k t_i\leq1}}
                 f^{(k)}\!\left(\sum_{i=0}^k t_i v_i\right)
                                            \,dt_1\cdots dt_k\; .
 \tag{3}
$$
For a proof integrate first in $t_k$ at fixed $t_1,\ldots,t_{k-1}$. The derivative of the argument is $v_k-v_0$. This gives the difference of the two formulas of order $k-1$ divided by $v_k-v_0$. Continuity in the nodes and the volume $1/k!$ cover repetitions. The proof uses the fundamental theorem of calculus in Hilbert norm, justified by the reflected analytic kernel. For $k=0$ take evaluation at the node.

Apply (3) separately in each group. Every resulting product uses one of a finite number of bounded columns $F_{P,q,k}$ from Section 2 in each occupied group. Its positions lie in disjoint compact scaled intervals. Their minimum distances are bounded below along the chosen sequence. The product measure has bounded total mass even as positions within one group coalesce. There is no inverse power of their minimum separation.

At the limiting positions the columns of a group become the identity and $\partial^k P/k!$ at its single limiting point. These are independent since the full derivative basis can be extended to include every order in (2). Independence of the tensor products across groups follows from [the elementary waves and Wick products](OPE_UV_FINITE_FAMILIES.md#2-independence-of-the-elementary-maxwell-waves). In particular this works for the enlarged space, with no lower bound on a determinant in the original untransformed coordinates.

## 4. Transport of the lower bound

Write $V_q(s)$ for the linear combination of the transformed columns with all positions at $r(s+u_i)e_0$. A coefficient column of Euclidean norm one in this basis represents an integral combination of separated product vectors of bounded total coefficient mass. Denote its norm by $N_q(s)$ and its error through ordinary single weight $D$ at $rs e_0$ by $E_{D,q}(s)$. The maps of the list vectors and of all the integrals commute with common positive time translation. In particular $N_q$ is nonincreasing. We explain how the three specific inputs of the margin argument apply to these columns.

**The comparison on increasing margins.** Expand the squared norm using the integrals (3) on both sides. At each tuple of integration variables the two sides separately have separated positions, with fixed bounds on the derivative labels in scaling coordinates. There are finitely many possible such labels. Sections 2–3 of [the margin estimate](OPE_MARGIN_TRANSFER.md#2-comparing-with-the-last-gaussian-on-a-longer-time-interval) supply the comparison to an analytic function in $z=1/s$, bounded on a common small complex disc and approaching the corresponding free expression uniformly on that disc. For sufficiently large integer $s$ up to $p^{\delta_1}$ the absolute error on each entry is bounded by $C p^{-\eta}$, where $p=q+O(\log\log q)$. These constants are for fixed bounded scaling inputs and the separated window. The total masses in (3) show that the same error holds after summation with the normalised coefficients.

One can avoid any measurable choice of comparison functions in the integrals. At fixed $q$ approximate the integrals by finite sums on the simplices, preserving the mass bound and approximating the finitely many required real Gram entries to error at most $p^{-\eta}$. Simultaneously approximate the free integrals uniformly on the smaller closed complex disc, by continuity on the separated compact set. Choose comparison functions just for those finitely many samples. Their weighted sum $G_q$ is bounded on the disc and has the stated properties. The number of integrations in the actual underlying moment bound is never increased by this procedure. In particular the comparison with the limiting free function on the disc remains only $o(1)$ and is not multiplied by a diverging coefficient norm.

**The analytic comparison does not vanish identically.** Along a convergent subsequence of unit coefficient columns, the free analytic comparison tends on a smaller disc to that of the limiting derivatives in Section 3. Indeed the positions for the integral in each group tend to their common centre, and all free kernels are continuous on the compact separated set considered. At any small positive $z$ the limiting free function is the squared norm of the translated limiting combination. It is positive by independence and injectivity of the heat translation. Thus for a finite $l$ and $c_0>0$ along this subsequence at least one coefficient of $G_q$ through order $l$ has modulus at least $c_0$. Cauchy's formula provides this lower bound for large $q$. Evaluating at $z=1/(i s)$ for $1\leq i\leq l+1$, invert the fixed matrix of powers of $1/i$. The remainder is at most $C s^{-l-1}$. Hence $\max_i|G_q(1/(i s))|\geq c' s^{-l}$ for large $s$.

Choose $\delta>0$ with $\delta<\delta_1$ and $\delta(l+1)<\eta$. Take $s_*=\lceil q^\delta\rceil$. The comparison to the physical Gram entries and monotonicity give
$$
                         N_q(s_*)\geq c''s_*^{-B}
 \tag{4}
$$
for some fixed $B\geq l/2$. No lower bound on the ordinary Taylor coefficients of the untransformed input was used.

**The absolute high remainder.** For $s\geq s_*$ and $s\leq a/r$, [equation (11) of the margin estimate](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index) and (3) give at each fixed $D$
$$
                   E_{D,q}(s)\leq C_D q^{P_0}s^{-D-1/4}\; .
 \tag{5}
$$
In fact the projection at time $rs$ is the same throughout the integral, and integration against it is linear and continuous. The exponent $P_0$ can be fixed for the finite set of derivative labels before choosing $D$. Neither (4) nor (5) requires a comparison between products with two simultaneous positions inside a collapsing group.

Choose $D_0$ large enough that $\delta(D_0+1/8-B)>P_0$. On $V_{D_0}(rs)$ the [finite-weight dilation estimate](OPE_MARGIN_TRANSFER.md#6-propagating-a-lower-bound-outwards) gives a norm ratio at least $\lambda=A^{-D_0-1/8}$ in passing from $s$ to $As$, for a sufficiently large fixed $A$ and small $rs$. Subtract the projection through $D_0$ before this translation and use contractivity on the remainder. This gives
$$
       N_q(As)\geq\lambda N_q(s)-(1+\lambda)E_{D_0,q}(s)\; .
$$
On iterating and dividing at each step by the accumulated $\lambda$, the errors cost at most
$$
         C q^{P_0}s_*^{-D_0-1/4}
                    \sum_{i\geq0}A^{-i/8}=o(s_*^{-B})\; .
$$
For the last translation between margins in a fixed compact subset of positive times, use the positive least norm ratio on the finite single-field family by injectivity and continuity. The same error estimate applies with a fixed multiplier. Using (4) gives
$$
           N_q(a/r)\geq c_a s_*^{-B}(a/(rs_*))^{-D_0-1/8}\; .
 \tag{6}
$$
In particular this lower bound is a fixed power in $r$ up to powers of $q$. Dividing (5) at $s=a/r$ by (6) gives a bound $C_{a,D} r^{D-D_0+1/8}$ for $D\geq D_0$, by the choice of $D_0$.

To obtain (1) uniformly, suppose it failed for some $N$. For increasing integers $l'$ choose $q\to\infty$, configurations and nonzero vectors violating the estimate with weight $l'$ and constant one. Extract the preceding convergent subsequence of nodes and normalise each combination in the transformed basis, which does not affect the ratio of error to norm. Pass to a further subsequence for the coefficient columns. The argument then gives a **fixed** weight $D>D_0+N$ for this subsequence with ratio $o(r^N)$. For $l'\geq D$ this contradicts monotonicity of the projections. This proves (1). $\square$

## 5. Application to the actual retained sums

Take the geometry of [the signed mean estimate](OPE_RG_SIGNED_MEAN.md#2-application-to-the-straight-grids) and make two further restrictions.

* The union of available placements has at most $J$ distinct centres, independent of $j$.
* Within each alternative the gaps between different occupied positions are at least $c_1/j$. The entire window has length at most $c_2/j$. There is no such minimum between placements in **different** alternatives.

Let $X$ have $\mathbb E|X|\leq L^{pj}$ for **any fixed finite** $p\geq0$, with the same fixed patch radius. At grid $j$ take the physical pullback. For every $N>0$ there are a fixed finite ordinary cutoff $D_N'$ and constants independent of the coefficients such that in the successive physical upper limits,
$$
 \operatorname{dist}_{*}\big([\widehat X],\mathcal V_{D_N'}(ae_0)\big)
               \leq C_N j^{-N}\|[\widehat X]\|_* + C_N L^{-j}\; .
 \tag{7}
$$
The inequality in upper limits means that the positive part of the difference between the left side and the first term on the right has successive upper limit at most $C_N L^{-j}$, uniformly over the allowed observables. In particular (7) gives absolute convergence on uniformly bounded families of reflected vectors, irrespective of the power $p$.

Indeed decompose $X$ as in [equations (2)–(4) of the signed mean note](OPE_RG_SIGNED_MEAN.md#1-an-estimate-for-overlapping-alternatives). Only subsets of permitted alternatives occur, so the within-product separation persists. The [joint replacement](OPE_RG_REAL_PATCHES.md#2-simultaneous-replacement-of-normalised-factors) and its rectangle extension, at a fixed accuracy exponent greater than $p+2$, give a vector of products through a fixed finite weight per slot, up to a norm error bounded by $C L^{-j}$. All the resulting coefficients have finite bounds at fixed $j$. At that $j$ the positions on the retained comparison grid range over a finite set. Thus after taking the physical limits the estimate (1) applies uniformly on the fitted coefficient balls, whether or not the coefficients themselves converge. To compare scales choose $q$ with $r=L^{-q}\asymp1/j$ and rescale the positions into a common compact window. This gives (7) by the triangle inequality.

For each fixed power and fixed number of placements, any fixed vector approximable in the physical limits by these trials belongs already to some **finite** ordinary single-field space, since the latter is closed. The required cutoff can depend on the power and the number of placements. This does not prove the same assertion when that number increases with $j$. In particular [the signed Chebyshev construction](OPE_RG_LOG_DISTANCE.md#1-a-retained-approximation-with-a-fixed-power-cost) uses a growing number of second positions. Its radius and power estimates alone do not meet the hypotheses of (7).
