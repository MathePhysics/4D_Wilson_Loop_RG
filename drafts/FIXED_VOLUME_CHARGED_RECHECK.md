# Recheck of the charged estimates

24 December 2026 · [Charged comparison](FIXED_VOLUME_CHARGED_TESTS.md)

This check isolates the two changes to the marked calculation in the straight chart. The starting scalar calculation is the [lifted Wilson integration](FIXED_VOLUME_WILSON_LIFT.md). It uses the original projected action on the regular branch, the faithful distance for large defects and the residual real factors on the other branch. In particular, citing the theorem on ordinary characters downstairs would not justify the first step.

## 1. A polynomial at each declaration

Use one old slot per oriented fine edge of each straight path, with separate slots for separate traversals. The physical variables of common edges are still identified. The new bin endpoints at the first step are fine vertices, hence no connector is needed. Write $U_e$ for the matrix with its two endpoint changes and put

$$
 \Delta_e=(\chi(\xi_e)-1)U_e ,
 \qquad d\xi=c^{[y]}-c^0_{\rm bulk}.
$$

Here $\xi$ denotes the primitive of (T4), distinct from the real anchor of the substitution. In a selection of whole bins the factors on internal endpoints cancel. Since the scalar in $\Delta_e$ is gauge invariant, this holds in exactly the same forest section as for the bare words. Work first at fixed labels and real variables.

**Which flags freeze an edge?** Use $b_0$ for the displacement threshold in [S2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2117), $x=g^{-2}$ and $h_{\rm cut}=x^{-3/8}<b_0/4$. A displacement above $h_{\rm cut}$ is declared. It need not freeze anything. The witnesses used below are only a failed output test or a displacement of size at least $b_0/2$. The latter is necessarily declared. By the [strict margin](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2519) and the [lifted version](FIXED_VOLUME_WILSON_LIFT.md#4-the-first-integration-with-frozen-decisions), a marked plaquette must have one of these witnesses within a fixed range. The threshold $\delta_0$ for a lifted failure was chosen so that a plaquette of distance at most $\delta_0$ is unmarked. In particular this implication holds also for an equality in the marking test.

Choose a fixed radius $r$ covering the old edge, all data of its primitive, all local decisions for the scalar changes, and the margin neighbourhood of any plaquette therein. Include the additional ranges of the local real origin when recording the determining support. Enlarge the zero part of the taper to cover both endpoints and the entire old decision box of an edge whenever a witness lies within $r$ of it. One can first fix the microscopic ranges, then $M$, then this taper range, then the lower threshold on $x$. The taper range is polynomial in $M$ since the new microscopic ranges are fixed. Its width for estimating first differences is unchanged. Take the collar radius $K_c=\lceil A_*\log(2+x)\rceil$ in output units sufficiently large that all these fixed neighbourhoods around any one witness fit strictly inside its collar.

In particular $t_z=t_{z'}=t_e=0$ on each relevant edge $e=[z,z']$. By [the old argument identity](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2982), the group argument is $\exp(v_e)X_e^0$ and both endpoint powers are identity. The phase, matrix and endpoint factors of the changed edge are therefore constant in the active physical chart at fixed real anchor and displacement. Their product has norm at most two. On the complementary region the new difference is identically zero on the physical data by the margin, and is continued by zero. There is no differentiation across a choice of nearest centre or a solution of a finite cochain problem.

**Encoding the change.** For each [declaration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2950) $P$ let $A_P$ consist of the candidate slots in the fixed neighbourhoods of its flags. This is a set fixed by the indices, even before taking chart suprema. Inside the real integral set the changed coefficient to zero unless there is an actual witness for the edge within the above range. A small displacement flag by itself therefore contributes no change. If a witness exists, compute the coefficient once from the frozen data, taking the bounded local default when required. Two different compatible declarations cannot both own that slot or share any of its decision labels, by the $2K_c+2$ joining rule. This uses the distance between the flags, even though the full recorded determining supports may overlap.

Multiply the unchanged scalar declaration integrand, including the new real tile indicators and other residual scalar factors, by

$$
                 B_P=\prod_{e\in A_P}(1+\sigma_e\Delta_e).
 \tag{R1}
$$

Use the bare marked substitution everywhere else. For a full selected configuration every nonzero change occurs once, because $\xi_e$ can be nonzero only within bounded distance of a mark. Then

$$
 \prod_P B_P\prod_e(1+\sigma_e U_e)
             =\prod_e(1+\sigma_e\chi(\xi_e)U_e)
$$

in the algebra of disjoint slots. On rejected configurations the scalar product vanishes. Average the full product over the common labels. This order is needed when bulk and edge choices use the same labels. On a partial family (R1) reads only that declaration's real variables, the prescribed output data and its labels. Consequently the deletion identity in [the last connected sum](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3052) holds. No change is made in the exterior Gaussian, the real precision, the scalar Taylor subtraction or the set of integration sites. The coefficient of the empty slot set in (R1) is one.

## 2. Cost before taking the logarithm

Write $n(P)=n_B(P)+n_{\rm cut}(P)$. At fixed $B,M$, $|A_P|\le C_{B,M}n(P)$ by bounded multiplicity and the fixed radius about each flag. Charge the monitoring regions and the paths to the connected support of the declaration once, even for the empty marked selection. The resulting enlarged support size is at most $C_{B,M}(1+K_c)^4 n(P)$ before projection. Thus it can also be used for the [comparison of periods](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3063).

Give each added slot the [A2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2097) weight $e^\mu\alpha/g$. Taking a supremum for **each subset** first gives

$$
 \sum_{D\subset A_P}(e^\mu\alpha/g)^{|D|}
    \sup\big\|[\sigma_D]B_P\big\|
       \le (1+2e^\mu\alpha/g)^{C_{B,M}n(P)} .
 \tag{R2}
$$

The same bound holds for coefficients on a fixed larger ball of multipliers on the changes, with a changed constant. The connected support charge is separate. The other contacts still use their own distinct-slot bound. Dropping only the exclusions between the new and old lists increases the absolute sum. In particular no distinguished Gaussian coordinate is needed for a new occurrence, and the proof for the original free terms retains all the original slot exclusions.

In the [absolute marginal](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3033) and [contact sum](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3040) the combined exponent per declaration, after the extra support and slot charges, is bounded above by

$$
 -c x n_B-c x^{1/4} n_{\rm cut}
        +C_{B,M}(1+\log(2+x))^9 n(P).
$$

The ninth power includes the original summation over distant contacts. This also pays for the fixed-range enlargements at the first step. Keep a positive fraction of $cx n_B$ for the doubled output price, decrease the price if needed, and take $x$ large. The remaining bound is $\exp[-c' x^{1/4} n(P)]$. The count of declarations at a root is at most $(C_{B,M}(1+K_c)^{C_{B,M}})^{n(P)}$. A root at a changed slot has a flag within the fixed neighbourhood. Thus the incident sum of these decorated declarations is exponentially small in $x^{1/4}$. A nonempty output failure set retains the extra $\exp(-c''x)$ on removing one of the two prices.

For the three successive tree sums the only change is this weight at a declaration vertex. The near relation still includes all possible contacts. The walk factors still see the same integration sets. In the final incompatibility sum the factors (R1) on two compatible lists multiply in the same contractive algebra. An overlap of selected slots gives zero there. Hence the same rooted tree majorants apply including the new supports, and the empty gas term is one. The logarithm is taken only after this step. In particular a zero tile factor or a vanishing scalar density on a partial selection is never inverted. This yields the positive-degree estimate with the amplification of (A2), and after removing it the usual $O_M(g)$ bound. The effect on the scalar history comes solely from the unmarked lift and the tile factors.

## 3. One rectangle on a growing quotient

Use the notation of [T8 through T11](FIXED_VOLUME_CHARGED_TESTS.md#7-a-product-of-differences). Write $S=m^{1/4}DA$ for the terminal side count, $V=S^4$, $X$ for terminal strength and $Y$ for the **minimum** strength along this history. No comparison from below of $Y$ by a fixed multiple of $X$ is used.

The fixed-count convergence statement at [the end of the rounded-path proposition](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2425) alone would be insufficient. Instead use the [per-slot norm](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3251). The number of slots in any one terminal rectangle is bounded by $s_*=20\max A$. At all earlier grids the slots are straight unit segments, with outward angles $\pi$ or $\pi/2$. Parallel sides, distinct rectangles and relevant period images have separation bounded below in grid units. Hence the multiplicity constants of [the packing estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3242) are uniform. Restricting to slots of one cycle commutes with the divisions at all levels by [the whole-bin identity](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327). This includes its closing adjacency. No coefficient from a product of different cycles enters a single-cycle division.

On a passing field set all failure variables to zero. Let $L_i$ be the sum of the marked log entries using slots only in cycle $i$, with the bare singles included. Its sum norm in the algebra of disjoint slots is at most $C s_*$. This follows by summing incidence over its slots after dropping positive weights. In the same norm the difference from the deterministic reference is at most

$$
 C s_*\frac{C_M(Y^{-1/8}+e^{-c_M r})+C_{M,r}e^{-c_M Y}}
                  {(1-q_1)\min_a\gamma_a}
 \tag{R3}
$$

for fixed marked compensation radius $r$, by the [source estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3364) and [ladder recursion](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3378). The constants outside $C_{M,r}$ are independent of $r$. On a bounded ball exponentiation is Lipschitz with constant $e^{Cs_*}$ by the power series. Extraction of a full normalised trace is a contraction. This proves the individual comparison before integration without a factor depending on $V$ or $m$.

If all plaquette distances are at most $X^{-1/4}$, the coordinate tree gives an error $t=C S^2 X^{-1/4}$ as in Section 7 of the draft. Let $\omega(t)$ be the supremum of the distances of four-tuples with commutators within $t$ of identity from the commuting set. Compactness gives $\omega(t)\to0$. After fixing the tree the entire field differs from a flat field by at most $t+\omega(t)$ per edge. Here $S^2=O(h^{9/2})$ for $h=\log(2+X)$. Eventually the two fields lie in one passing chart. Indeed a displacement of maximum size $\rho$ from a flat field costs at most $4\rho$ in each plaquette. Use the flat anchor on this chart by [independence at fixed slot set](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3255). In left logs divide the displacement vector by its maximum norm and vary the resulting direction by one complex scalar on a fixed disc inside the chart. Cauchy's estimate on this disc gives a derivative bound independent of the number of links. At the flat point the deterministic reference reads one, since the loop lifts to a closed contractible word. This adds at most $C_{s_*}(t+\omega(t))$ to the single-cycle error.

The factor comparison for a rectangle contributes $O(e^{-cD})$ by the geometric sum in the draft. In particular $|r_i|\le2$ for large $j$. Combining these estimates gives

$$
 \limsup_{j\to\infty}\limsup_K \delta\le C_* e^{-c_M r},
 \qquad \delta=\sup_i|1-r_i S_i|,
 \tag{R4}
$$

where the supremum also covers the retained fields and $S_i$ extracts the entire $i$-th cycle of $\exp L_i$. Constants may be large at fixed $M$. The empirical value of $X$ at a fixed $j$ need not converge as the cutoff is removed. The limits use the upper and lower strength bounds from [calibration](FIXED_VOLUME_COVER_COMPARISON.md#2-calibration).

## 4. Direct bound on products of differences

Here is a separate check of the place in (T10) where the number of cycles grows. It gives a stronger bound on the passing part. Work at one retained terminal field. Strip off the scalar density exactly, as permitted when the failure set is empty by [the density formula](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2209). The marked log is

$$
 L=\sum_{i=1}^m L_i+\sum_{p\in\mathcal C}L_p ,
$$

where $p$ runs over individual records meeting at least two cycles. Let $J_p$ list the cycles containing its slots and let $a_p$ be its connected support size. At minimum support rate $\kappa>0$ the marked norms give

$$
 \sum_{p\in\mathcal C}e^{\kappa a_p}\|L_p\|\le C m,\qquad
                   a_p\ge c D |J_p| .
 \tag{R5}
$$

For the second assertion choose one slot endpoint per met cycle. These points are pairwise at distance at least $c_0D$ in the periodic metric. A doubled spanning tree of the support visits them all with length at most $C a_p$. The successive first visits alone cost at least $c_0 D (|J_p|-1)$. This also works across a periodic seam. Only records **with slots** on a second cycle are assigned to $\mathcal C$. Dependence of one-cycle records on common field arguments causes no difficulty at a fixed field.

The local linear functional $\mathcal F_i$ takes the empty coefficient minus $r_i$ times the full-cycle coefficient and kills intermediate slot sets. Its norm is at most $1+|r_i|$. Their product applied to $e^L$ is the signed selection for all the differences. Expand only the second exponential, that of the records in $\mathcal C$. For a list $p_1,\ldots,p_n$ let $U=\bigcup_b J_{p_b}$. Outside $U$ the result factors exactly into $1-r_i S_i$. On the remaining cycles bound the one-cycle exponentials and the functionals by $C_0^{|U|}$ and contract the chosen records in projective norm. This estimate holds for tensors connecting multiple cycles by first taking simple tensors and then the infimum of the sums of products of their norms.

Take $\sigma=\max\{\delta,e^{-\kappa cD/4}\}$, with $\delta<1$ once $r$ and the strengths are large. The absolute contribution of the list before its factorial is at most

$$
 \sigma^m\prod_{b=1}^n
       (C_0/\sigma)^{|J_{p_b}|}\|L_{p_b}\|.
$$

For large $D$ the additional factor per record is at most $e^{\kappa a_p/2}$ by (R5). Sum over lists with $1/n!$, dropping further slot exclusions for the upper bound. The signed evaluation therefore satisfies

$$
 \left|(\otimes_i\mathcal F_i)e^L\right|
    \le \sigma^m \exp(Cm e^{-c'D}).
 \tag{R6}
$$

This argument does not factor the gauge measure over rectangles. It retains the cancellation on every untouched cycle. Only now integrate against the positive reduced scalar law on the retained fields. Its normalised mass is at most one.

## 5. Other fields and limits

On the excluded fields use the full coefficient bound before any division by the density at a field. For a nonempty failure set $I$, the weight of a product contributing to $[u_I]$ is at least $e^{\lambda X|I|}$ because the labels in a nonzero product are disjoint. For an empty failure set with a plaquette above $X^{-1/4}$, the classical action instead supplies $e^{-c\sqrt X}$. Summing all unweighted incidences and exponentiating costs $e^{CV+Cm}$, including the signed functional. The [product-ball mass estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1289) costs at most $e^{CV(1+h)}$ after scalar division. Hence the $m$-th root of the loss is bounded by

$$
 \exp\{C(DA)^4(1+h)+C-c\sqrt X/m\}=o(1)
$$

since $D\asymp h^2$, $m\asymp h$. The factor $|\Gamma|^{6/m}$ from (T3) is bounded. The pressure exponent in (T8) is bounded by a constant $C_P$ independent of the marked radius. In the telescope the unmarked calculation is continued after the marked stop on the two comparison cubes, with $O(1+\log h+i)$ extra steps for the $i$-th pair. The summable weights are $L^{-4i}/m$. Postponing the replacement of $E$ by one until the bounded flux measurement or the original pressure comparison keeps the order of the limits in $l$ unchanged.

Combining (R4) and (R6) with (T9) bounds the ordered upper limit of $|1-\widehat F|$ by $e^{C_P} C_* e^{-c_M r}$. For the lower bound used in (T12) it suffices to fix **one** $r$ making this less than $1/4$, then take $j$ sufficiently large and hold it fixed. The estimate on the reflected arrays uses the same radius, stop and factors. This proof of strictness needs no interchange of the radius and cutoff limits. For the stronger convergence to one in (T11), the [exact compensation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3411) identifies the evaluated coefficients and numerical divisors for different $r$ on the same physical history. One may then take the infimum of the bounds over fixed radii.

## 6. Consequence and scope

The power on $C_x$ is $(2/N)^2$. The two end norms in (T2) give a power $1/(Nk')$ on their product. Thus bounding all three divided norms by $D_j$ in the cutoff upper limit costs $D_j^{1/k+2/(Nk')}$. Raising the resulting inequality to $N^2/4$ gives (T12) with a strictly positive constant independent of the fixed replica count. For any nonzero subgroup $H$ some character of $\Gamma$ is nontrivial on $H$, since the characters separate points. Its sum on $H^3$ in the $12$ entry is $|H|^2\sum_{h\in H}\chi(h)=0$. The spectral limit at increasing powers contradicts (T12) for such a tie once the class-zero simplicity argument gives (E5).

The [finite checks](check_fixed_volume_flux.py) include exact integer tests of (R1) and of the signed selection underlying (R6) for overlapping slot masks. They test the algebra. The uniform estimates above rely on the manuscript's mixed-chart bounds and the [earlier lifted scalar calculation](FIXED_VOLUME_WILSON_REVIEW.md). This recheck concerns the two charged extensions and their use in (T12). It does not independently certify the earlier unmarked lift or the exchange of two copies used for class-zero simplicity.
