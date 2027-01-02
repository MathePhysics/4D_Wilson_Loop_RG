# The signed pair inside the interacting marked iteration

We work out which part of the fixed-separation completeness question survives the actual integrations in I and P. We use the [short-gap test with fixed input labels](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions). This choice removes the need to run the moving-source induction on a sequence of incoming labels of growing degree. It does incur an exponential sum of absolute coefficients. We pay it explicitly.

**Result.** In the reflected Gram calculation one can delete the whole connected logarithmic coefficient between the two reflected groups at a sufficiently fine joining grid, with an exponentially small physical error. One must keep the internal connected coefficient of each pair. From that grid onwards the remaining problem can be written using only the one-source derivative and the two-source derivative of the actual raw logarithm on the given scalar trajectory. There is no inversion of a dimension-$D$ physical map in this part. We give the residual formula and a sufficient estimate below. We have not obtained decay of the residual on the later grids.

**Choice of iteration.** In [the Core's induction](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23690) reality of the scalar exponent is imposed after taking the integrals and products. Its positivity argument uses the positive scalar integrand and Jacobian. It cannot be applied to the signed observable by taking real parts of its separate factors. In [the Supplement's backward summation](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5487) the two runs have equal terminal coupling. The geometric convolution and the weighted coupling sum are absorbed in units $m_i=\Lambda(i+1)t^i+\hat g_i w$. In [W, lines 4239–4255](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4239) this leaves a term $(K-j)w$ in the coupling difference and a separate comparison of dressed words on the same support. In the calculation here each alternative uses the **same** cutoff and unmarked history. Varying $t_j$ varies the marked occurrence and its rounding. The backward coupling comparison supplies no small factor for that change. We use I's straight integration with P's scalar slots to follow this particular numerator.

There is now an [exterior measurement of the full Gram error](OPE_RG_EXTERIOR_TEST.md#4-what-happens-to-the-mixed-logarithmic-rows) which accounts for all later mixed terms at once. It keeps the physical contraction and uses only one signed half in its final pairing. Its recovery probe belongs to the space of retained products. Restricting the approximating observations to a single patch leads to [a separate conditional problem](OPE_RG_CONDITIONAL_WITNESS.md).

## 1. Ordering the limits

Choose an infinite-volume limit of P, a native $a>0$ and reflection about zero. For fixed $A,B,\varphi,l$ use $Z_{n,T}$ and $p_{n,j}$ of [the period argument, equation (1)](OPE_SIGNED_PERIODS.md). To make the scales unambiguous, $n$ is the reciprocal gap parameter and the fixed straight block is $M=L^{m_0}$. The mesh is $h_j=L^{-j}$. There are $O(n)$ alternatives, each with exactly two labels, at $a$ and $a+t_j$ where $2/n\leq t_j\leq3/n$. For a fixed constant $\kappa$ we have
$$
 \sum_j |p_{n,j}|\leq C_\varphi e^{\kappa n}\;,\qquad
                 \kappa=\frac{R\sqrt l}{2}\log(3+\sqrt8)\; .
 \tag{1}
$$
Indeed the absolute coefficient sum of $\mathsf T_k(2x-1)$ is $\mathsf T_k(3)$ by its roots and alternating coefficients. Use $|k|\leq Rn\sqrt l/2$ and the ordinary Riemann sum of $|\varphi|$.

Fix a finite output weight $D$ and a basis $\Phi_1,\ldots,\Phi_d$ through this weight, including the identity, with null directions omitted in the chosen limit. Let $c\in\mathbb C^d$ and set
$$
               Y_n(c)=Z_{n,T}-\sum_{\alpha=1}^d c_\alpha[\Phi_\alpha(ae_0)]_T\; .
$$
At cutoff $K$ this notation uses the actual microscopic stencils and finite numerical calibration of P. Take $K\to\infty$ first at each $n,T$. Choose periods $T=T_n$ along the given sequence, tending to infinity so slowly that
$$
                               T_n^4=o(\log n)\; .
 \tag{2}
$$
One can repeat periods, for example taking the last available one below $(\log n)^{1/8}$. By [the joint limit](OPE_SIGNED_PERIODS.md#3-passing-the-signed-sum-through-the-period-limit) all entries of this finite Gram calculation converge. Thus for each fixed $c$,
$$
 \lim_{n\to\infty}\lim_{K\to\infty}\|Y_n(c)\|^2
       =\left\|\mathcal R_a(h_\varphi)-\sum_\alpha c_\alpha
                                 [\Phi_\alpha(ae_0)]_\infty\right\|^2\; .
 \tag{3}
$$
Convergence is uniform on bounded sets of $c$. The limiting Gram matrix on the independent columns is invertible, so the minimisers of the original quadratic forms stay in a fixed ball at large $n$ and sufficiently late cutoff. Alternatively minimise the right hand side only after taking both limits. Finally let $D\to\infty$. This order is legitimate by strong convergence of the nested projections. No bound uniform in $D$ for the moving-root constants below is needed in this order. The cost of cancellations as $n$ grows remains.

## 2. The actual one-step estimates used

Use the positive logarithm convention of [P, lines 611–626](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L611). A marked row $F$ has an ordinary part and terms $u_I F_I$ for nonempty sets $I$ of failures. Both the failure variables and the source variables have square zero. For a fixed slot keep the weighted **sum at that slot** of the local chart suprema of its records, with weights $e^{k|S|+\lambda X|I|}$ for determining support $S$ and strength $X$. For a joint row keep both roots and paths in the support. Use a common weak rate with the fixed input and output reserves of [I, lines 3104–3114](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3104). The scalar logarithm, its finite-period corrections, masks, precision, extraction of the strength, and probability denominator are exactly those of the unmarked quotient. They are held fixed under all marked variations.

For use **after** the join do no marked jet subtraction and introduce no new divergence. Use the crude deterministic substitution and raw integrated logarithm at every step, with the scalar changes of representatives. Let $\mathcal T_i$ denote the resulting linear update of a single row at step $i$, and $\mathcal B_i(U,V)$ the coefficient of two distinct source variables when the input logarithm has just the two marked terms $z_- U+z_+ V$. The maps have the following bounds in the stored norms, where $g_i=X_i^{-1/2}$ and $\mathcal D_i$ denotes the ordinary deterministic substitution. For separated roots let $d_i$ be their periodic distance in **output** cells, up to a bounded rounding loss.
$$
 \begin{aligned}
 \|\mathcal D_i U\|&\leq C\|U\|\;,\\
 \|(\mathcal T_i-\mathcal D_i)U\|&\leq C g_i\|U\|\;,\\
 \|\mathcal B_i(U,V)\|&\leq C g_i^2 e^{-c_0 d_i}\|U\|\|V\|\; .
 \end{aligned}
 \tag{4}
$$
The [proof keeping displacement parity](OPE_RG_DISPLACEMENT.md) improves the middle line to $C g_i^2\|U\|$ in an explicit grouping of the raw records. It also computes the leading term of the last line. Here and below constants allow fixed losses of radii and exponents. The linear estimate applies also when the incoming row already carries $z_-z_+$. In that case it has only **one** marked occurrence.

We detail the calculation inside the integration, since the power of $g_i$ in (4) and the possibility of iterating a weak norm both matter.

1. In [I, lines 2965–2988](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2965) every ordinary reading is split into its zero-displacement term, its free difference and the two contact terms. The zero-displacement exponential factors before the logarithm by the disjoint product. Its marked part is linear, so it gives no $\mathcal B_i$. The actual reading on a contact uses the union of the selected collars. The subtracted free copy uses the identical clip. Old mandatory rows and missing-label singletons use only the prescribed contact alternative. In particular one cannot replace the calculation by dividing by the scalar coefficient at the actual failure set.
2. For an old support of size $s$, the traversal and independent equation blocks in [I, lines 3121–3127](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3121) bound the deterministic weight multiplying its chart supremum by
$$
 \exp\big(C D_1 k(1+q_0)^4(1+s/M)\big)
               (1-Ce^{-c q_0}/r)^{-C(1+s/M)}\; .
$$
Here $q_0$ is the fixed bottom truncation radius and $r$ the input chart radius. The slack in $M$ and $q_0$ bounds this by $C_M e^{ks/4}$ even with the fixed enlarged output rate $D_1k$. Retaining one or two marked paths changes only the fixed charges. Thus the next step can use the same stored weak exponent. There is no sum over $M^4$ freely translated roots at a specified source. This proves the first line of (4) without imposing vanishing Taylor readings.
3. For a step ending at index $j$ put $J=1+j$. Use [P, lines 405–417](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L405) with $h=J^{-2/5}$ and $K_c=\lceil A_*\log(2+J^{16/15})\rceil$ in the proof of I. At a free difference in [I, lines 2996–3004](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2996) the first displacement costs $g_i|z_v|$. The rest of the Taylor sum is bounded using $(1-u)^{-q-1}$ with $q\leq CMs$ and $u=(C\Delta_{\rm tail}+C_M h)/r$. Its logarithmic cost linear in $s$ fits the spare exponent after choosing $M$ and then the lower strength. For each marked occurrence choose one of its slots. Nonzero products have distinct chosen slots. The owner-to-displacement distance exponential and the row sum in [P, lines 652–658](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L652) pay the product of $|z_v|$ by a small part of the Gaussian, including repeated $v$.
4. A contact need not have a displacement factor. With the amplification $\alpha/g_i$ per occurrence, assign each contact to just one declaration for the estimate. For declaration data $D_P$ the slot product in [I, lines 3040–3046](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3040) costs at most $\exp(C_M|D_P|(1+\log(1/g_i))^5)$. This follows by counting owners within $C(1+\log(1/g_i))$ and summing the remaining half exponential farther away. Since $|D_P|\leq C_M(1+\log X_i)^4 n(P)$, the loss is $o(X_i h^2)n(P)$. The price is $c X_i$ per output failure and $c X_i h^2$ per large displacement, with $X_i h^2\geq J^{1/6}$ in [P, lines 469–487](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L469). Here one applies [I's marginal comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2898) at the auxiliary threshold strength, divides out that strength, and uses the actual $X_i$ in the integral. The contacts at the other declarations remain recorded.
5. The near groups, the walks between marginal covariance blocks and the logarithm each spend one support reserve in [I, lines 3048–3059](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3048). The bound on the amplified absolute sum is uniform. Recovering a term linear in an input costs $g_i/\alpha$ and a term with two independent inputs costs $(g_i/\alpha)^2$. The latter has a connected support through both owners. Reserving part of the enlarged output exponent gives $e^{-c_0 d_i}$. There is no additional factor two for the mixed coefficient, since the two possible orders cancel the Taylor factorial. The enlarged failure price leaves a further $e^{-c X_i}$ on newly mandatory terms.
6. The scalar compensation on a nonempty label multiplies each marked logarithmic row by the prescribed exponential at the labels, independently of the marked variables. Its cost is bounded by [I, lines 3190–3198](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3190), charging the per-label loss to the spare price. There is no marked compensation from a new choice of physical section here. The weak incoming ball in [I, (A1)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2093) can always be used by dividing each input by its norm times a fixed large number, then using homogeneity of the indicated coefficients. This is coefficient extraction in the given charts. Real decisions are never differentiated.

These are estimates for the indexed series before mandatory extraction. In splitting contributions within these series we always use the same fixed choices of indices, anchors and scalar changes as in the full computation. Only their recombination is asserted to give the physical density. In particular a tagged summand need not be a gauge invariant law on its own.

## 3. Joining on the actual quotient

Fix $D$ as in Section 1. Choose a sufficiently fine compatible terminal grid $f$ for the fixed labels and a constant $B_0$ large enough for their rounding, disjoint noise corrections and the estimates below. Increase $B_0$ later if needed. Choose $q$ on the progression from $f$ with
$$
                    B_0 n\leq h_q^{-1}< M B_0 n\; .
 \tag{5}
$$
Take $a$ retained at all these grids. At a given selection each half has either one ordinary label or the two labels $A,B$. Use P's prescribed moving controls up to $q$ for each actual label separately. Positions of the $B$'s in **different alternatives** can be much closer than $h_q$. They never occur together on one side. Running all of them as independent simultaneous slots would invalidate the owner count and the support condition for the corrections.

For one joint selection, the minimum spacing up to $q$ is bounded below by $c B_0 M^s$ in cells at $s$ ordinary steps above $q$. The two opposite halves are separated by at least $c a B_0 n M^s$ for all large $n$, including across the far mirror. Constants in these inequalities can be chosen independently of $B_0$ once bounded rounding losses are absorbed. At $q$ each input single has units bounded by $C_{B_0,D} n^P$ with some fixed $P$, and at $s$ earlier steps one can multiply these by $R_0^s$ with fixed $R_0$. This is [P, lines 2497–2512](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2497) applied to the isolated histories, since $q-f=m_0\log_M n+O_{B_0}(1)$. Use the finitely many fixed weight bounds before choosing the grids. Incomplete words cost fixed factors. No differentiation of order depending on $n$ is applied to the charts.

Here is the strengthening of the separation count needed for the two halves. Use these units for each slot. At each step the normalised multiple rows and single discrepancies stay inside the joint input ball by [P, lines 797–812](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L797). For this use the **smaller** distance $c B_0 M^s$. The one-step change of units costs at most $R_0^4$, and the single discrepancy sums a geometric loss against the period exponential. Controls have fixed supports and sizes in these units by [P, lines 1115–1125](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1115). For an output row meeting both halves now retain the larger distance. A new connection in the raw logarithm has to join both groups. A linear image of an earlier connecting row still carries both endpoints. The deterministic traversal retains the projected path, and a compensation attaches at an actual failure label. Thus a spare exponent at **this step** pays for the larger distance. Equivalently, for the total normalised rows touching both halves at depth $s$ above $q$ one can use the weaker recursion
$$
 E_s\leq C_1 E_{s+1}+C_1\exp(-c_1 a B_0 n M^s)\; .
 \tag{6}
$$
To see it directly, separate terms containing an old connecting row by varying that row in the absolute series with all other data fixed. The norm is bounded by the first variation in [I, lines 3054–3059](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3054), the crude deterministic map and the assignment estimate of Section 2. The other terms contain a connected union spanning the groups, as in [P, line 793](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L793). This argument also covers a connection through the multiplication of assigned terms at a common failure. It never estimates an internal $A,B$ connection by the distance across the mirror. The constants $C_1,c_1$ are fixed by the rates, unit ratios and fixed input controls before $B_0$ is increased. The initial logarithm has no such row. The bounded preliminary block satisfies the same estimate with changed constants. Summing $C_1^{s+1}\exp(-c_1a B_0 n M^s)$ gives $E_0\leq C\exp(-c_2 a B_0 n)$.

At $q$ use the full finite-quotient logarithm. For instance with two positive labels and log rows $F_A,F_B,F_{AB}$ the positive coefficient after selecting both is
$$
                         H^+=F_{AB}+F_A F_B\; .
 \tag{7}
$$
This is a product in the disjoint failure algebra. The negative coefficient is formed on the actual reflected stencils. For both halves together, after removing the scalar exponential, let $H^{-+}_{\rm sel}$ be the coefficient of the full choice. The new mixed **log** row is $H^{-+}_{\rm sel}-H^- H^+$. In the partition expansion the subtraction cancels exactly the partitions with no block meeting both groups. Every survivor therefore has the gain of (6). Attaching paths to the centres at $\pm ae_0$ costs at most $\exp(C B_0)$ per group since its diameter is $O(B_0)$ in these cells. This constant is independent of $n$. No path of the length of the mirror separation needs to be added to a surviving joint row.

Now sum the alternatives with the coefficients of $Y_n(c)$ in each half, conjugating on the negative side. This is exact because there is one new variable per half and the choices in the two halves are independent. Denote the rows by $H_0^-,H_0^+,J_0$. Uniformly on a fixed ball of $c$, increasing $P$ to cover the fixed products of input powers, we have
$$
 \begin{aligned}
 \|H_0^\pm\|&\leq C_{B_0,D} n^P e^{\kappa n}\;,\\
 \|J_0\|&\leq C_{B_0,D} n^{2P}
                    \exp\big((2\kappa-c_2a B_0)n\big)\; .
 \end{aligned}
 \tag{8}
$$
This use of an increasing number of alternatives is just the triangle inequality applied **after** the bounded-slot estimates. The slot multiplicity in every application of the contact count is at most four. Equation (8) keeps the full finite-period histories within each half, so there is no error from replacing a quotient pair by a cover pair.

For the physical identity up to this stage, expand the selections before integration. A latest noise divergence of [P, lines 990–1002](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L990) has zero integral because all other corrections at that step avoid its differentiated links. The spacing used above ensures this even within each pair. There are no later corrections after $q$. Integrate later empty kernels first. This proves equality of the final moments with the original ones. It does not identify the adjusted conditional density at $q$ with the unadjusted conditional density.

## 4. Following the joint logarithm down to the last integral

Number the steps from $q$ to $f$ by $0\leq i<m=(q-f)/m_0$. At step $i$ use the actual scalar transition, including all its quotient corrections. Write $s_i=h_q M^i$ for the mesh. In the two square-zero variables the marked logarithm is
$$
                z_-H_i^-+z_+H_i^++z_-z_+J_i\; .
$$
Extracting coefficients at the next step gives the exact recursion
$$
 H_{i+1}^\pm=\mathcal T_i H_i^\pm\;,\qquad
 J_{i+1}=\mathcal T_i J_i+\mathcal B_i(H_i^-,H_i^+)\; .
 \tag{9}
$$
There are only two possibilities for the old marked occurrences in a term of degree $z_-z_+$. A row already containing both labels excludes every other marked occurrence. Otherwise exactly one occurrence from each single is used. The ordinary deterministic term is separated before this count. The scalar changes of representatives are fixed and linear on the marked logarithm. Thus (9) includes all mandatory coefficients. It does not replace the joint logarithm by a product of two conditional expectations.

Let $\mathcal U_{v,u}=\mathcal T_{v-1}\cdots\mathcal T_u$ for $v>u$, with $\mathcal U_{u,u}=1$. At the last grid write $\Lambda_f(R)$ for insertion of the full failure polynomial $R$ in the unmarked density. That is, multiply by the scalar exponential, extract $[u_{B(V)}]$ at the actual failure set of the retained configuration $V$, integrate, and divide by the unmarked integral. In this notation
$$
 \begin{aligned}
 \|Y_n(c)\|^2={}&\Lambda_f(H_m^-H_m^+)
       +\Lambda_f(\mathcal U_{m,0}J_0)\\
       &+\sum_{i=0}^{m-1}
        \Lambda_f\big(\mathcal U_{m,i+1}
                     \mathcal B_i(H_i^-,H_i^+)\big)\; .
 \end{aligned}
 \tag{10}
$$
The norm on the left at finite cutoff is the actual reflection norm. Each right hand term uses the original denominator. In particular $\Lambda_f$ is linear in the failure polynomial, and it is only the complete sum that has the positivity of the left hand side.

For the endpoint bound let $V_f=(T_n/h_f)^4$. At a fixed sufficiently fine $f$ the retained strength stays in a compact positive interval at late cutoffs. Remove the scalar vacuum factor. On the all-passing neighbourhood obtained by restricting each link to a fixed sufficiently small ball around one, the classical cost and the lower lists are bounded by $C_f V_f$, and the product of Haar volumes is at least $e^{-C_f V_f}$. The unmarked law is positive. The upper bound for the absolute numerator follows from the nonnegative classical cost, bounded scalar incidence per site and the majorant exponential with the failure prices dropped. Thus, as in [P, lines 1314–1319](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1314) but retaining the volume,
$$
 |\Lambda_f(R)|\leq e^{C_f V_f}\|R\|\;,\qquad
 |\Lambda_f(UV)|\leq e^{C_f V_f}\|U\|\|V\|\; .
 \tag{11}
$$
For a product the two roots can remain disconnected. The second bound follows directly by summing the disjoint coefficients. It does not require connecting them to form a new rooted record.

Choose $B_0$ so that $c_2a B_0>2\kappa$. By (4), $\|\mathcal U_{m,0}\|\leq C^m$ and $m=O(\log n)$. Equation (2) implies $e^{C_f V_f}=n^{o(1)}$. Hence there is $\eta>0$ such that
$$
             |\Lambda_f(\mathcal U_{m,0}J_0)|\leq C e^{-\eta n}\; .
 \tag{12}
$$
This proves the announced deletion **after propagation and physical normalisation**. Stopping at $q$ and applying the absolute mass estimate there would cost an exponential in $(T_n/h_q)^4$, which would destroy (8). Keeping arbitrary large periods at this endpoint without a separate volume argument would also be insufficient.

## 5. The remaining estimate on the interacting trajectory

Write $\mathscr Q_{n,K,D}(c)$ for the sum of the first and third terms in (10), with the actual period $T_n$. For the chosen labels, margin and test, (3) and (12) give the identity
$$
 \boxed{\displaystyle
 \|W_a(\varphi)\|^2
    =\lim_{D\to\infty}\inf_{c\in\mathbb C^d}
       \lim_{n\to\infty}\limsup_{K\to\infty}
                       \operatorname{Re}\mathscr Q_{n,K,D}(c)\; .}
 \tag{13}
$$
The upper limit avoids any assertion of separate cutoff convergence for the tagged terms at fixed $n$. The lower limit gives the same answer after $n\to\infty$ by the uniform estimate (12). We need no positivity or separate limit for the summands. The only new starting data in $\mathscr Q$ are the two single rows on the actual quotient. All further terms come from (9). Vanishing of (13) for every pair and compact even test is equivalent to ordinary polynomial completeness by [the support criterion](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions).

Here is a sufficient estimate using just norms of the propagated singles at the successive scales. Let $C\geq1$ bound the linear update in (4) and put $\nu=\log_M C$. Up to fixed factors the root distance at step $i$ is at least $a/s_{i+1}$, taking $f$ sufficiently fine. By (4) and (11),
$$
 \begin{aligned}
 |\mathscr Q_{n,K,D}(c)|
  &\leq C_f e^{C_f V_f}\mathscr A_{n,K,D}(c)\;,\\
 \mathscr A_{n,K,D}(c)
  &=\|H_m^-\|\|H_m^+\|\\
  &\quad+\sum_{i=0}^{m-1}
       (h_f/s_{i+1})^\nu\,g_i^2 e^{-c_3 a/s_{i+1}}
                         \|H_i^-\|\|H_i^+\|\; .
 \end{aligned}
 \tag{14}
$$
Indeed the exponent in the first factor of each summand counts only the steps **after** the new connection was created. No inverse of the physical section is applied to that connection. The $H_i^\pm$ in this formula are the images of the signed rows of (7) including the single-field subtraction. Taking the absolute values of the alternatives first would defeat this use of (14).

One can avoid a quantitative demand from the terminal volume in this sufficient test. Suppose for each $\epsilon>0$ some fixed $D,c$ give, for every sufficiently large **fixed** period $T$ in the sequence,
$$
 \limsup_{n\to\infty}\limsup_{K\to\infty}
             \mathscr A_{n,K,D,T}(c)
       \leq \epsilon C_f^{-1}\exp\big(-C_f(T/h_f)^4\big)\; .
$$
Then the analogue of (12) holds for each such $T$ and the limiting squared error is at most $\epsilon$ by (14) and the period lemma. In particular zero on the left for every such $T$ would suffice. Alternatively in (2) any bound $O_{D,c}(n^{-\alpha})$ for (14)'s second line and sum, in cutoff upper limit with fixed $\alpha>0$, would absorb the endpoint cost. These are strong sufficient tests. Only (13) is an equivalence.

**How far the direct bound goes.** With the crude estimate on the singles in (8), (4) gives
$$
            \|H_i^\pm\|\leq C_{B_0,D} C^i n^P e^{\kappa n}\; .
$$
For any fixed $\eta'>0$ the part of the sum in (14) where $s_{i+1}\leq c_3a/((2\kappa+\eta')n)$ is therefore exponentially small even after the endpoint cost. By taking $B_0$ large this includes any prescribed fixed number of steps past the join. At coarser scales the factor $e^{-c_3a/s_{i+1}}$ can no longer absorb the two absolute coefficient sums. At fixed $D$ the geometric contraction of [P, lines 1093–1111](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1093), even if one switches to its adjusted scheme, would give only a power of $n$ through $O(\log n)$ steps when started with that absolute bound.

To prove convergence one still needs to control the **signed** sum of the single rows $F_{AB}+F_A F_B$ together with its subtraction, or establish compensating cancellations between the last product and the new mixed rows in (10). The early connection is disposed of by (12). The same reasoning cannot discard the later mixed rows. The simplified expression in (13) keeps the physical quotient, scalar trajectory and all later interactions. No Gaussian approximation of the mark or identification of an individual logged row with a conditional covariance has been made.

There are now three further calculations of this loss. [The displacement expansion](OPE_RG_DISPLACEMENT.md#6-applying-the-result-to-the-signed-column) keeps the joined function, its gradient and its Hessian together through the Gaussian integral on the actual background. It saves a power of $g$ on the single-source error. [The quadratic iteration](OPE_RG_QUADRATIC_FLOW.md#3-products-on-successive-grids) propagates this improvement through the prepared isolated cover recursion. [The signed translation calculation](OPE_RG_SIGNED_GAUSSIAN.md#3-a-scalar-estimate-that-includes-singular-contractions) sums the displacement coefficients before taking norms and proves the required summability on the limiting Gaussian equation quotient. The last argument uses exact sampling of null fields. Those identities are unavailable on the full set of nonlinear and mandatory rows in (14).

## 6. A restriction on any nonzero deficit

There is a useful converse at fixed period. It separates a discrepancy surviving on a fixed grid from a loss of control at ever finer grids. Suppose $\|W_a(\varphi)\|^2=\delta>0$. Take any fixed finite trial $D,c$. By the period lemma, at every sufficiently large fixed $T$ in the sequence the limiting squared error as $K\to\infty$ and then $n\to\infty$ is at least $\delta/2$. The threshold for $T$ may depend on the trial. In this paragraph all histories have this fixed period.

Put $b_i=(\|H_i^-\|\|H_i^+\|)^{1/2}$, including the terminal $i=m$. For $0<\theta<c_3/2$ set
$$
 L_{n,K}=\max\left(b_m,\ \max_{0\leq i<m}
                             e^{-\theta a/s_{i+1}} b_i\right)\; .
$$
There is a constant $c_{f,T,\theta}>0$ such that
$$
         \liminf_{n\to\infty}\liminf_{K\to\infty} L_{n,K}
                              \geq c_{f,T,\theta}\sqrt\delta\; .
 \tag{15}
$$
Indeed on inserting this maximum into (14) the remaining sum is bounded uniformly in $n$ by a constant times
$$
 \sum_{j\geq0} M^{j\nu}
                       \exp\big(-(c_3-2\theta)a M^j/h_f\big)\; .
$$
This uses the common lower strength bound. Use (10)–(12) on this period to obtain (15).

In particular if $b_m$ and all $b_{m-j}$ for each fixed $j\geq1$ tend to zero in successive cutoff upper limit and gap limit, the maximum must be attained along grids with $s_{i+1}\to0$. On those grids at least one signed row has norm at least a fixed positive multiple of $\exp(\theta a/s_{i+1})$. This conclusion is about the actual marked rows of the trial, up to a subsequence. It follows by excluding successively each finite collection of terminal grids in (15). The initial crude estimate also excludes $s_{i+1}\leq\theta a/((\kappa+\epsilon)n)$ for any fixed $\epsilon>0$. The estimate still allows a maximum between these regions. The same proof works for any fixed trial with strictly positive limiting error. A lower bound for one trial therefore cannot by itself establish a nonzero deficit after projection.

For a sufficient test with increasing weight one can first keep $T$ fixed and let the trial depend on $T$. If a sequence of finite trials approximates the target in this weighted maximum, the upper bound from (14) transfers the approximation to the physical quadratic form with its stated constants. To deduce the infinite-volume single-field claim one must also control the dependence of the trial on $T$. Equation (13) takes each finite trial through the volume limit first, avoiding that extra inference.
