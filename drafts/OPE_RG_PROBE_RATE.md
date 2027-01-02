# Exact exponential rate for two bounded analytic probes on the retained grid

This calculation compares the unresolved continuum gap with observations **before** removing the retained mesh. It gives both upper and lower bounds. We do not know the value of the resulting rate in the Yang–Mills state.

Use the common infinite-volume limit and positive time $a$ of the [support theorem](OPE_GAP_SUPPORT.md#2-a-support-formula-using-only-reciprocal-integer-gaps). [Section 6](#6-keeping-the-individual-output-weights) gives the exact weighted formula. Write $Q=1-P_{\rm sing}$ for the complement of ordinary single fields and
$$
 f_{AB}(t)=Q[A(ae_0)B((a+t)e_0)]\;,\qquad
 S_*=\inf_{A,B} S_{AB}\; .
$$
Here $S_{AB}$ is the distance from zero to the support of the corresponding even vector distribution in that theorem. Use a countable filtered basis including the constant. The value is $\infty$ for a zero distribution, including when all the pairs vanish after projection. Put $r_*=\exp(-S_*^2/8)$ with the corresponding zero convention.

## 1. The quantity measured at the retained mesh

For a fixed $\eta>0$ let $j$ be $\eta n$ rounded up to the common progression and put $s_j=L^{-j}$. Let $b$ be $3\log_L n$ rounded up to the same progression. Use the finite grid of possible time differences
$$
                   I_n=[1/n,2/n]\cap L^{-b}\mathbb Z\; .
$$
An integer $n$ here need not be a power of $L$. Both positions are retained through grid $b$ at large $n$. Their separation in $b$ units is at least a constant times $n^2$. The control parameter $\eta$ determines the relation between the separation and the inverse logarithm of the mesh. It is independent of a loss in a stability estimate.

At each of the two positions allow a gauge invariant polynomial of the links in a box of radius $r$ in $j$ units. Give each of $F,G$ the bound one on the weak input charts of the raw step, including the real group. One may use the supremum on a common fixed complex tube about the full compact group containing these charts. Include the real values on frozen arguments. For fixed $r$ the support charges of this bound are constants. No degree restriction is placed on $F,G$.

Let $E_{n,r}(\eta)$ be
$$
 \lim_{d\to\infty}\limsup_{T\to\infty}\limsup_{K\to\infty}
 \sup_{t\in I_n,\ F,G}
   \operatorname{dist}_{*,K,T}\!
         \left([\widehat{F(a)G(a+t)}],\,\mathcal V_{d,K,T}(ae_0)\right)\; .
 \tag{1}
$$
The hat uses the original conditional kernels for the joint observation on grid $j$. The approximation space in (1) is made of ordinary microscopic single labels. For each finite $d$ the Gram argument uses an independent limiting basis. The limit in $d$ exists by monotonicity. The outer supremum over radii in the next statement is after the rate at fixed radius. Put
$$
                  B(\eta)=\sup_{r\in\mathbb N}
                        \limsup_{n\to\infty} E_{n,r}(\eta)^{1/n}\; .
$$
The real bound one and positivity show $0\leq B(\eta)\leq1$.

**Theorem.** For each fixed $\eta>0$ and every pair of basis labels, with $p_A>d_A+1/8$, $p_B>d_B+1/8$ fixed, we have
$$
 \begin{aligned}
  L^{-\eta(p_A+p_B)} e^{-S_{AB}^2/8}
             &\leq B(\eta)\leq e^{-S_*^2/8}\;,\\
                  \lim_{\eta\downarrow0}B(\eta)&=e^{-S_*^2/8}\; .
 \end{aligned}
 \tag{2}
$$
In particular vanishing of $B(\eta)$ for **one** fixed $\eta>0$ is equivalent to the ordinary polynomial four-point identity, hence to single-field completeness in the polynomial cyclic space. The proof here requires bounded analytic size in (1). [The subsequent short-distance argument](OPE_RG_REAL_PATCHES.md#6-polynomially-small-gaps-and-the-exact-two-probe-rate) proves the same formula for arbitrary joint functions normalised in the actual marginal $L^1$.

## 2. Why the restricted time grid gives the exact rate

We first prove for each fixed pair
$$
        \limsup_{n\to\infty}
       \left(\max_{t\in I_n}\|f_{AB}(t)\|\right)^{1/n}
                       = e^{-S_{AB}^2/8}\; .
 \tag{3}
$$
The continuous support bound gives the upper estimate since $t\leq2/n$. When $S_{AB}=0$ use the fixed polynomial growth bound and when $S_{AB}=\infty$ the function is identically zero. For the lower estimate it is insufficient to move the argument by one grid interval using only a first derivative. That would introduce a power error before taking an exponential rate.

Take $n=2k$, so the right endpoint is $1/k$. Write $h=L^{-b}$, $N=\lfloor n/\sqrt{\log n}\rfloor$. Interpolate at $2/n$ from the $N$ consecutive grid points just inside that endpoint, including it if it is a grid point. They are all in $I_n$ at large $n$ since $Nh=O(n^{-2})$. The sum of absolute interpolation coefficients is at most $C^N$. Indeed after rescaling by $h$, the target is between zero and one unit beyond the last point. Bounding numerator factors by $N$ gives the sum at most $N^{N-1}2^{N-1}/(N-1)!$.

By [the positive-gap holomorphy bound](OPE_PAIR_CRITERION.md#2-holomorphy-in-the-whole-right-half-plane), Cauchy on discs of radius $1/(3n)$ about the interpolation interval bounds the $N$th derivative divided by $N!$ by $C n^p(3n)^N$ with $p$ fixed. The divided-difference remainder for vectors follows by pairing with real linear functionals of norm one and taking a supremum. The product of distances is at most $(Nh)^N$. Thus
$$
 \|f_{AB}(2/n)\|\leq C^N\max_{I_n}\|f_{AB}\|
                          +C n^p(3nNh)^N\; .
$$
The second term has $n$th root tending to zero and $C^{N/n}\to1$. The [reciprocal integer support formula](OPE_GAP_SUPPORT.md#2-a-support-formula-using-only-reciprocal-integer-gaps) along $k$ gives the lower rate in (3). This proof keeps the sharp constant at the endpoint of the window.

## 3. Upper bound from the two independent fits

Fix $r,\eta$, a desired error power $P_0$ and an arbitrarily small $\varepsilon>0$. Use the two independent ordinary fits in [Section 2 of the patch-space proof](OPE_RG_PATCH_SPACES.md#2-lower-bounds-from-the-actual-marked-iteration), fitting $F$ and $G$ at **their own centres** at grid $b$. Here no Haar projection is needed. The initial chart bounds at grid $j$ are $C_r$. We claim the ordinary products used for the comparison may be chosen to have total absolute physical coefficient at most
$$
                    C_{D,r,\varepsilon} L^{2\varepsilon j+C_{D,\varepsilon} b}
 \tag{4}
$$
with error at most $C_{D,r,\varepsilon} L^{-P_0 j}$ in the reflection norm.

Indeed for the isolated row choose the tolerance in [P, lines 1093–1105](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1093) so the forward norm $|\pi F|+w(F)$ grows by at most $M^\varepsilon$ per ordinary step. The sum of the two bounds there is at most $(1+2\delta)|\pi F|+(a+\delta)w(F)$ if the small tolerance is $\delta$ and $a<1$ is the transverse rate. The unscaled norm equivalence is fixed for this choice. Hence the end reading of one row at $b$ has size at most $C_{D,r,\varepsilon}L^{\varepsilon j}$. The preceding comparison uses only the fixed-weight graph, and one may make this tolerance smaller without changing the straight scalar law.

To convert a desired reading at $b$ into coefficients of ordinary microscopic labels, translate the individual centre to the reference root and continue the physical section from $b$ to its fixed comparison end. This gives at most $L^{C_{D,\varepsilon} b}$ additional growth by the bounded maps and the fixed calibration inverse. No inverse for the product all the way back to $j$ is incurred in these **physical** coefficients. To estimate the earlier history of the matched row, one uses the backward sum with terminal difference zero as in [equation (6) of the fixed-patch note](OPE_RG_FIXED_PATCH.md#3-matching-the-whole-analytic-row-at-fixed-weight). Thus the sum is bounded at $j$ in the incoming units, even though a separate estimate on the microscopic coefficients multiplied by the earlier growth would be too large. This proves (4). The simultaneous error estimate (3) of the patch-space note applies with no initial exponential penalty. Taking $D>P_0+3$ and using $b=o(j)$ gives the claimed error. A fixed width cell supplies uniformity in the periods by [the reflection argument](OPE_RG_UNIFORM_PATCHES.md#3-the-pressure-cost-and-final-integral).

For fixed $n$ the fitted product positions belong to a finite set. The coefficient balls in (4) are bounded at this stage. Consequently the Gram upper limits for their distance to the ordinary single span can be estimated using the limiting Gram matrices and then $d\to\infty$. Explicitly approximate each of the finitely many limiting products by its ordinary projection through $d$ and use the triangle inequality with (4). The coefficients of the finite trial for each product can be taken from the limiting Gram calculation. Finite-entry convergence on the bounded coefficient balls justifies the estimate even for probes varying with $K,T$. We obtain
$$
 E_{n,r}(\eta)\leq C L^{-P_0 j}
       + C L^{2\varepsilon j+C_{D,\varepsilon} b}
          \max_{\substack{A,B\ \text{in the finite basis through }D\\t\in I_n}}
                       \|f_{AB}(t)\|\; .
 \tag{5}
$$
Use (3) for this **fixed finite** list before varying $P_0$ or $\varepsilon$. Taking the upper $n$th root bounds the rate by $\max(L^{-P_0\eta},L^{2\varepsilon\eta}r_*)$. The right side is independent of the fixed radius $r$. Let $P_0$ be arbitrarily large and $\varepsilon$ arbitrarily small. This proves the upper bound of (2).

## 4. Lower bound using the opposite fit

Fix $A,B$ with finite $S_{AB}$. Choose $P_0$ so that $L^{-P_0\eta}<e^{-S_{AB}^2/8}$. For each $t\in I_n$ fit the **ordinary** pair by retained polynomials as in [the prescribed-accuracy proof](OPE_RG_RETAINED_ACCURACY.md). The stencils can be put in a fixed radius $r$ depending on $P_0,A,B$. The same representatives work at all these positions. Their chart bounds at the retained grid are at most $C L^{p_A j}$ and $C L^{p_B j}$. Indeed equation (4) of that proof bounds the coordinates in the fixed section $J_{\rm aux}$, and each of the finitely many polynomial representatives is bounded on the fixed tube. The error after replacing the pair is at most $C L^{-P_0 j}$ by the uniform version.

Divide the two representatives by these respective bounds and use them as admissible probes. For each fixed $n$ take the physical Gram limits on the original pair and a finite ordinary trial space. The distance is Lipschitz in the target, so after letting $d$ increase in (1) we obtain
$$
         \max_{t\in I_n}\|f_{AB}(t)\|
             \leq C L^{-P_0 j}+C L^{(p_A+p_B)j}E_{n,r}(\eta)\; .
 \tag{6}
$$
There is no lower bound on the norm of an arbitrary nonzero retained product used here. The strict choice of $P_0$ and (3) now give the claimed lower bound. If all $S_{AB}$ are infinite the upper bound already gives zero. Finally take $\eta\downarrow0$ on each fixed pair and then the supremum of the limiting lower bounds to obtain (2). $\square$

## 5. What changes for arbitrary functions of the two patches

Let $E^{(1)}_{n,r}(\eta)$ be defined as in (1) with a single arbitrary gauge invariant function on the union of the two boxes and with mean absolute value at most one in the actual marginal. The analytic product trials belong to this larger ball. At each **fixed** radius there is a useful upper estimate
$$
              \limsup_{\eta\downarrow0}\limsup_{n\to\infty}
                     \big(E^{(1)}_{n,r}(\eta)\big)^{1/n}\leq r_*\; .
 \tag{7}
$$
Indeed, in the Haar projection argument [of the fixed-patch note](OPE_RG_FIXED_PATCH.md#2-eliminating-arbitrary-dependence-on-the-local-links) the degree parameter $k=\lceil A(1+j)\rceil$ can be chosen with
$$
             A\leq C_r(1+P_0)/\log(2+P_0)
$$
to reach error $L^{-P_0 j}$, increasing $C_r$ for bounded $P_0$. This follows from the factorial remainder, whose exponent contains $-A\log(A/(e C_r'))$. The sum of the product chart norms at the two patches is at most $C_{r,P_0}L^{B_r(P_0)j}$ with
$$
                B_r(P_0)\leq C_r''\big(1+(1+P_0)/\log(2+P_0)\big)
$$
by the tensor basis estimate and the Haar comparison. Divide each product by its two chart bounds and apply Section 3, or use (5) at a higher internal accuracy to absorb the entire coefficient sum. The upper $n$th root is at most $\max(L^{-\eta P_0},L^{\eta B_r(P_0)}r_*)$. For fixed $A_0>0$ take $P_0=A_0/\eta$. The second factor satisfies $\eta B_r(P_0)\to0$. Let $A_0$ tend to infinity after $\eta\downarrow0$. This proves (7).

In particular an estimate that each fixed analytic probe has a small higher-order remainder would not suffice for (2). Its upper bound concerns all the probes in the normalised chart ball at once, and its lower bound uses representatives chosen to increasing accuracy as $\eta$ decreases. The calculation in this section gives no uniformity in $r$ for the Borel bound (7). The stronger result uses a separate [estimate on individual physical coefficients](OPE_RG_SHORT_READING.md#4-a-bounded-dual-family-near-the-probe) and [a comparison of joint densities](OPE_RG_REAL_PATCHES.md#4-from-rectangles-to-densities). It identifies the rate one would have to force to zero, without asserting that it vanishes.

## 6. Keeping the individual output weights

One can sharpen (2) without any uniform statement in the weight. Give the nested basis its true filtration degrees $d_A$, including $d_1=0$ for the identity. In the notation above,
$$
 \boxed{\displaystyle
        B(\eta)=\sup_{A,B}
           L^{-\eta(d_A+d_B)}
                           \exp(-S_{AB}^2/8)\; .}
 \tag{8}
$$
This assertion concerns the analytic chart normalisation of Section 1. In particular the supremum on the right is a maximum at each fixed $\eta>0$ if it is positive. Indeed only finitely many degrees can contribute above any fixed positive threshold.

**Lower bound.** In the replacement proof one may take $p_A=d_A+\varepsilon$ and $p_B=d_B+\varepsilon$ for any fixed small $\varepsilon>0$. Here all centres are aligned down to $b$. On the microscopic history up to $j$ one uses the existing physical column of its own weight. The improvement of its cost **at** grid $j$ is exactly [P, lines 2163–2165](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2163). In the unscaled physical step the diagonal in ordinary degree is $M^{-w}$ in each weight, the strictly lower blocks are bounded, and the remaining error is power small on the common portion. Choose decreasing grade weights to make the strictly lower blocks small and then make the index sufficiently large. The inverse product from the fixed calibration end up to $j$ costs $C_\varepsilon L^{(d_A+\varepsilon)j}$ including the finitely many coarser grids. Earlier grids still have the original fixed geometric allowance relative to that value at $j$. The fit made **after** $j$ uses the general input estimate (4) of [the retained replacement](OPE_RG_RETAINED_ACCURACY.md#3-matching-in-the-opposite-direction), so the larger fitting weight does not enter the exponent of that value. Thus (6) gives the lower bound on taking $\varepsilon\downarrow0$ separately for each pair.

**Upper bound.** First consider a single analytic probe with chart bound one and radius $r$. In the actual physical reflection space at finite cutoff write $R_D$ for its microscopic single fit through weight $D$, made at $b$ as in Section 3. For every $w\leq D$ also fit the same retained observable through weight $w-1$. For this smaller fit use the physical end $f_{w-1}$, a fixed grid in a centred single-source calculation. Use the root translation of [the uniform period proof](OPE_RG_UNIFORM_PATCHES.md#2-what-is-put-in-the-cell) to make the calculation at the same physical point as $R_D$. All the subtractions represent the same observable up to their respective errors. Their control histories can differ. The comparisons in this paragraph are comparisons of **physical vectors**, not differences of their adjusted conditional densities.

For $0<\varepsilon<1/4$ the smaller single fit $R_{w-1}$ can be made with error
$$
      \|[\widehat F]-[R_{w-1}]\|_*
                             \leq C_{r,w,\varepsilon} L^{-(w-\varepsilon)j}
 \tag{9}
$$
at positive integer $w$ for which a basis label occurs. Here and in the next estimates use sufficiently late cutoff at each grid, with constants uniform on the large periods. To verify (9), use the stable choice $a_1=M^{-w+\varepsilon}$ in [the fixed-order projection](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d). The exclusion of nonphysical eigenfunctionals in [P, lines 949–982](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L949) holds above $M^{-w}$ for the kernel through $w-1$. In fact a surviving eigenfunctional has polynomial growth after the curl argument and hence is a polynomial Maxwell reading. Its remaining weights are at least $w$. Choose the finite feedback with a strict spectral margin inside $M^{-w+\varepsilon}$, then the compactness cutoff and grade weights at that margin. The unperturbed physical inverse costs $M^{w-1}$ and one may take $b_1=M^{w-1+1/8}$ since $a_1b_1<1$. This includes the case with only the constant as physical reading. The backward difference estimate and the reflected array now cost $C_{r,w,\varepsilon}a_1^{(j-f_{w-1})/m_0}$ because the incoming analytic norm is bounded independently of $j$. This proves (9). The actual microscopic span is unchanged by the choice of estimates.

The high fit $R_D$ used for a product has single-vector error at most $C_{r,D} L^{-(D+1/4)j+C_D b}$ by the one-slot instance of the replacement calculation in Section 3 with the microscopic section as fitting family. For each fixed $D$ this is smaller than the bound in (9) at all $w\leq D$, for sufficiently large $n$. The triangle inequality gives that same bound on $\|[R_D-R_{w-1}]\|_*$. In the common nested physical basis the coefficients of $R_{w-1}$ at weight $w$ and above are zero **already at finite cutoff** by [P, lines 1996–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1996). The limiting one-position Gram matrix through $D$ is positive definite at $a$, and remains so uniformly near $a$ by continuity. At each fixed $n$ the corresponding cutoff Gram matrices at the finitely many positions thus have a common positive lower bound after the inner limits. Consequently each coefficient of $R_D$ at weight $w$ has modulus at most
$$
                     C_{r,D,\varepsilon} L^{-(w-\varepsilon)j}\; .
 \tag{10}
$$
For the constant use $\|[\widehat F]\|_*\leq1$ and the high fit error. There is no change to the filtration on projecting onto different weights. This use of the physical Gram bound avoids any lower bound on a Gram matrix of **products at coalescing points**.

Fit the two probes separately as in (5), retaining the product error estimate there. In its second term use the individual coefficient bounds (10) instead of (4), summing over the finitely many pairs. Apply (3) and take the upper $n$th root. For every fixed $r$ the resulting bound is at most
$$
 \max\left(L^{-\eta P_0},
       L^{2\eta\varepsilon}
       \sup_{A,B} L^{-\eta(d_A+d_B)} e^{-S_{AB}^2/8}\right)\; .
$$
The right hand side is uniform in the fixed $r$. Send $P_0\to\infty$ and $\varepsilon\downarrow0$ after taking the rate. This proves (8). $\square$

## 7. The first possible missing weight

Let $s_w$ be the minimum of $S_{AB}^2/8$ over the finite set with $d_A+d_B=w$, using $\infty$ for the empty set. Then
$$
                         -\log B(\eta)=
                   \inf_w\big(\eta w\log L+s_w\big)\; .
 \tag{11}
$$
If the deficit is nonzero for some pair, write $w_0$ for the first $w$ with finite $s_w$. On each compact interval of positive $\eta$ only finitely many lines in (11) can minimise. For $\eta>s_{w_0}/\log L$ the minimum is exactly $\eta w_0\log L+s_{w_0}$. In particular $w_0$ is the large-$\eta$ slope divided by $\log L$. Since a pair with the identity is saturated and the first nonconstant ordinary weight is four, $w_0\geq8$. Thus $B(\eta)\leq L^{-8\eta}$ in every case.

At the first possible weight, [the power-eight estimate (6)](OPE_RG_POWER_EIGHT.md#5-consequences-and-scope) supplies an extra arbitrary inverse power of the grid index at fixed radius. This refinement is conditional on the improved quadratic estimates there. It is not used to prove (8).

Even the limit $B(\eta)\to0$ at large $\eta$ therefore cannot distinguish saturation from a nonzero component. The relevant condition is **zero rate at one finite positive $\eta$**. No estimate above shows that all the $s_w$ are infinite.
