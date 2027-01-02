# Ordinary polynomial fields exhaust fixed patches with a power bound

Here we use the interacting iteration to extend [P's test for local terms](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2016). A fixed stencil may depend on the grid through an arbitrary integrable Borel function. We require a power bound on its mean absolute size, with a fixed but arbitrary power. No degree bound on the function is assumed. We first remove this freedom using an actual group integral and then use the stable estimate in P at a **fixed** weight chosen after that power.

The result can be applied to the original links and to the retained links of P. We use the retained case for [the signed test](OPE_RG_EXTERIOR_TEST.md). This proves an equivalence for its approximation problem in terms of ordinary local observables with a power bound.

## 1. The assertion

Use $s_j=L^{-j}$ and a native centre $ae_0$ in the positive half at fixed positive distance from both mirrors. Choose once a finite set of positive links in a bounded box of grid units about that site, with inverse links read by reversal. Allow any gauge invariant Borel function $F$ of this set such that
$$
                            \mathbb E|F|\leq C L^{p j}\; .
 \tag{1}
$$
The expectation is under the actual patch marginal, including the noises for a retained patch. In particular a nonnegative local function divided by its finite nonzero expectation satisfies (1) with $p=0$. The set, $C$ and $p\geq0$ are fixed. The function can change at every cutoff, period and mesh. Let $Y$ be $F$ on the original field if $j=K$, or $\mathbb E(F(V_j)\mid U)$ for a retained field at a common grid $j$ after the switch. This conditional mean on the original links is supported within the patch enlarged by [P's dependency radius](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L368), and is in the prescribed half for large $j$. For a finite maximum weight $D$ let $\mathcal V_{D,K,T}$ be the reflection span of the microscopic single labels of P at the centre through $D$, including one.

**Proposition.** Given also any $\sigma>0$, there is a finite $D$ such that in the original reflection norm, at each fixed sufficiently large period,
$$
 \boxed{\displaystyle
      \operatorname{dist}_{*,K,T}(Y,\mathcal V_{D,K,T})
                              \leq C_{T,\sigma,p} L^{-\sigma j}\; .}
 \tag{2}
$$
In the microscopic case take $K=j$ sufficiently large. In the retained case take $j$ sufficiently large, then $K$ sufficiently large at that $j$. The dimension bound may depend on the stencil, $p,\sigma$ and the fixed RG parameters. It is independent of $j,K,T$ and the choices of $F$. Constants may depend on the fixed positive margin. We make no identification of a limiting vector for a family that oscillates with the grid.

## 2. Eliminating arbitrary dependence on the local links

Write $m$ for the number of independent links in the patch. Give $G^m$ product Haar probability. Let $\mathcal P_N$ be the span of restrictions of polynomials of total degree at most $N$ in the matrix entries of the fixed defining representation and their conjugates on these links. Use the orthogonal projection $Q_N$ in Haar $L^2$, extended to Haar $L^1$ by its finite coefficient integrals. This space is real under conjugation and invariant under independent left and right translations, so $Q_N F$ is gauge invariant whenever $F$ is. Dependence on an inverse link is included. For fixed $m$ its dimension is at most $C(1+N)^b$ by counting monomials in a fixed number of scalar variables.

For an orthonormal basis $e_\alpha$ of $\mathcal P_N$, the sum of $|e_\alpha(V)|^2$ is constant by transitivity and invariance, and its integral is $\dim\mathcal P_N$. Consequently
$$
 \|Q_N F\|_\infty\leq (\dim\mathcal P_N)\,\|F\|_{1,{\rm Haar}}\;,\qquad
 \|Q_N F\|_{\rm chart}\leq (\dim\mathcal P_N)\,
                                         e^{C_m N}\|F\|_{1,{\rm Haar}}\; .
 \tag{3}
$$
Indeed the coefficient vector of $Q_N F$ has Euclidean norm at most $\sqrt{\dim\mathcal P_N}\|F\|_{1,{\rm Haar}}$ by integration of the evaluation vectors. To see the second inequality use left multiplication on each factor. On a matrix monomial of degree $d$ it is a quotient of the representation on $d$ tensor factors of the defining and conjugate representations, with multiplicities. Hence on $\mathcal P_N$, in its Haar Hilbert norm, the generator of a real Lie direction has norm at most $C_m N$ times the maximum direction size. Indeed the finite tensor action has this bound by differentiating each factor, and the quotient representation with its invariant scalar product has the same spectral bound on skew-adjoint generators. Complex directions follow by separating their real and imaginary parts. Exponentiation and the norm of evaluation at the real anchor give (3), also for frozen coordinates. Unitary conjugate entries on the group are continued using the inverse transpose. This argument does not bound individual coefficients in an ill-conditioned polynomial presentation.

For each of the two laws below, condition so that the density of the $m$ links relative to Haar is $e^{-P(V)}$ divided by its integral. Here $P$ is a real polynomial on the group of degree bounded by a fixed $d_0$, and
$$
                 0\leq P(V)\leq C_0(1+j)\; .
 \tag{4}
$$
The enlarged constants below are uniform in the conditioning data.

* On the original mesh condition on the remaining links. Keep the plaquettes touching the patch with their actual Wilson coefficients. Their number is bounded in terms of $m$, their degree is at most four, and their individual actions lie between zero and twice the bare strength. The linear bound on $g_0^{-2}$ follows from [W, lines 95–98](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L95) at fixed final coupling.
* At an output grid condition on the preceding field and all deterministic seeds. The $m$ links have the independent chord laws of [P, lines 350–356](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L350), with those actual means, whatever the rough choices. Take $P$ to be their sum of chord costs. For the needed upper bound on the incoming strength, fix one sufficiently fine coarser common end $f_0$. The strength there is bounded at late cutoffs by [P, lines 256–260](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L256). From the input of this step to $f_0$ there are $O(1+j)$ ordinary increments bounded by [I, lines 3162–3169](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3162) and [P, line 496](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L496). At fixed $j$ this entire segment is after the switch for sufficiently late cutoff. Telescoping gives (4). This argument does not replace an upper bound with logarithmic losses by a linear one without using the increments.

In either case the conditional density is bounded below by $e^{-C_0(1+j)}$, since the Haar normalising integral is at most one. The same lower bound holds on averaging over the conditioning data. Thus $\|F\|_{1,{\rm Haar}}\leq e^{C_0(1+j)}\mathbb E|F|$. The two-patch product defining the reflection form is integrable even for an unbounded $F$ satisfying (1), using the conditional upper bound $e^{C_0(1+j)}$ and disjoint patches. One can pass from bounded truncations in this form by the same bound.

Let $R_N=F-Q_NF$ and set $N=d_0 k$. The degree-$k$ Taylor polynomial of $e^{-P}$ in $P$ integrates to zero against $R_N$ by orthogonality. On the real interval in (4) its error is at most $(C_0(1+j))^{k+1}/(k+1)!$. The denominator is at least $e^{-C_0(1+j)}$. Therefore
$$
 \left|\frac{\int R_N(V)e^{-P(V)}\,dV}
                  {\int e^{-P(V)}\,dV}\right|
 \leq (1+\sqrt{\dim\mathcal P_N})\,\mathbb E|F|\, e^{2C_0(1+j)}
          \left(\frac{e C_0(1+j)}{k+1}\right)^{k+1}\; .
 \tag{5}
$$
We used $\|R_N\|_{1,{\rm Haar}}\leq\|F\|_{1,{\rm Haar}}+\|Q_NF\|_{2,{\rm Haar}}$. The polynomial factor in $N$ does not affect exponential decay. Given $\sigma$ and $p$ take $k=\lceil A(1+j)\rceil$ with $A$ sufficiently large that the right hand side is $O(L^{-(\sigma+1)j})$. The negative term $-A\log(A/(e C_0))$ in the exponent can be made arbitrarily large in modulus.

On the microscopic mesh condition now on the complement of both the patch and its reflection. No Wilson plaquette hits both for large $K$. Thus the two conditional patch distributions are independent, and their two errors (5) multiply. This proves the desired reflection norm bound on $R_N$. At a retained grid take first the conditional expectation through the last chord step, then through all preceding kernels. Equation (5) bounds the pullback of $R_N$ even in supremum norm. There has been no uniform approximation of an arbitrary Borel function on its support in the group.

It remains to handle $Q_N F$. Its rooted norm, including the fixed connected paths to the centre, is at most $C' L^{p'j}$ for some fixed $p'$ by (1), (3) and the Haar comparison just proved. In particular the increase in polynomial degree has been paid once, in this one bound. In the following steps $Q_N F$ is **one scalar slot**.

## 3. Matching the whole analytic row at fixed weight

We give the propagation argument because the finite polynomial span in [P, line 2020](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2020) is fixed there, whereas the dimension of $\mathcal P_N$ here increases with $j$. Fix $D>p'+\sigma+1$ and use [P's unscaled graph calculation](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1085), with
$$
       a_1=M^{-D-1/4}\;,\qquad b_1=M^{D+1/8}\;,\qquad a_1b_1<1\; .
$$
The initial estimate needed is the rooted analytic bound $U=C'L^{p'j}$ just proved. There are no constants from differentiating a degree-$N$ representation after that step. In fact P's scalar-slot proof [at lines 635–671](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L635) varies the whole slot divided by its rooted norm on a fixed circle. Its product Cauchy estimates count active link arguments. Here a link is one argument no matter how often it appears inside the polynomial. All fixed-order coefficient readings needed by the feedback are bounded by the same norm on smaller charts. The compactness estimate [P, lines 1032–1066](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1032) uses the unit ball of the ladder. These observations are why the growth in $N$ has already been accounted for. The polynomial is used as a scalar function of its links, never as a family of $N$ open contour slots.

For retained input introduce the scalar slot on that grid itself. For microscopic input perform the finite preliminary blocks first, with their bounded crude estimates. Start the comparison on a grid $j'=j-O_D(1)$ where the microscopic physical section has bounded slope. Choose a sufficiently fine fixed comparison end $f$ retaining the centre, such that the two reflected sites are separated by the required large number of cells, the control stencils do not meet and all fixed-order estimates apply. Write $k=(j'-f)/m_0$ for $M=L^{m_0}$. Increase $U$ by the fixed preliminary costs. Work on the cover with the identical linear controls on the raw slot and the physical section.

Write the incoming row at step $i$ as $S_i p_i+e_i$, with $S_i$ the section of the propagated physical column through $D$, $\pi S_i=1$ and $\pi e_i=0$. The coordinate map $D_i=\pi T_i S_i$ has inverse bounded by $b_1$ and $w(e_i)\leq C a_1^i U$. Choose the microscopic subtraction from that column with **the same physical reading at the end**. It exists by the bounded-slope induction and the initial invertible reading in [P, lines 1153–1159](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1153). Its membership in the span of the physical microscopic labels follows from [P, lines 1996–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1996). We need no bound on the norm of the end reading of the uncentred slot.

For the difference the transverse component remains $e_i$. Its physical coordinate $d_i$ has $d_k=0$, so
$$
       d_i=-\sum_{r=i}^{k-1}D_i^{-1}\cdots D_r^{-1}
                                      \pi T_r e_r\;,\qquad
       |d_i|\leq C U\,\frac{b_1 a_1^i}{1-a_1 b_1}\; .
 \tag{6}
$$
In particular the matched subtraction itself costs at most $C U$ at $j'$ by subtracting the difference from the original. Its earlier history grows at most as $C U b_1^d$ at $d$ preceding ordinary steps, by the inverse on the section, including a fixed initial transient. This is the needed control before the two alternatives are combined. No bound on the inverse of a high-degree basis of functions on $G^m$ occurs.

## 4. Returning to the original reflection norm

Use two cells with the actual reflected stencils. At either cell select the slot or the negative of its matching polynomial. At grids preceding the common start keep the alternatives separate. For the retained version in a mixed choice, the later slot depends on the earlier noise within its actual backward neighbourhood. Its physical radius is $O_M(s_j(1+\log(2+j))^2)$ plus its fixed patch size in physical units. For late $j$ every early differentiated link at the other site misses this neighbourhood. Thus the latest-noise identity of [P, lines 990–1002](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L990) applies, including to the mixed choices. If both alternatives are retained, their independent pullbacks in the original Gram square equal the joint evaluation on a single retained field by conditional independence of the disjoint seeds and transitions.

At the common start combine the two choices in each half in its own square-zero parameter. The single cover differences have the bounds in (6). Previous period discrepancies and log rows meeting both halves have a distance factor $\exp(-c/s_{j'})$ in their individual units by [P, lines 785–813](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L785). One must still check this after changing units. Use terminal scale $t=U a_1^k$ and scale $C R^d t$ at $d$ steps above $f$, where $R>\max(a_1^{-1},b_1)$ is fixed and large enough for the earlier histories. By (6) the signed singles fit these units. The individual earlier slots also fit at and above $j'$. Even paying $a_1^{-2k}$ on the inherited two-slot discrepancy leaves an exponential at that mesh. Later the one-step normalisation ratio is fixed. The bound for new connected rows at depth $d$ pays $\exp(-c M^d)$ up to the fixed end separation. The linear discrepancies sum the same exponential against a fixed geometric factor in $d$. This is precisely the induction in [P, lines 1115–1131](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1115). Constants depend on $D$ but the number of source slots is two.

At $f$ the unmarked scalar denominator is unchanged. At a fixed period the remaining integral with the actual failure extraction costs at most $C_{T,f}t^2$. One may see this by integrating the unmarked law on a fixed passing neighbourhood for the lower bound, and using the absolute exponential sums on the finitely many terminal cells in the numerator. The reflection error is thus at most
$$
       C_{T,f} U a_1^k\leq C_{T,D} L^{-(D+1/4-p')j}\; .
 \tag{7}
$$
The starting index $j'$ differs from $j$ by a bounded number of steps, absorbed in the constant. Equations (5) and (7) prove (2). $\square$

This proof has used the fixed-weight graph estimate of P. It is independent of the proposed stronger estimates in the changing-unit calculation. It also works if the Borel function reads several disjoint Wilson loop insertions inside the fixed patch, provided the product including all numerical factors obeys (1). A contour of fixed physical diameter occupies an increasing number of links, so this last observation does not apply to it.

The [disconnected-set extension](OPE_RG_SEPARATED_PATCHES.md) now gives the same type of estimate for a fixed number of links within distance $O(s_j^\alpha)$ for every fixed $\alpha>0$. It changes how the initial product is carried on the fine grids. [The reflected array proof](OPE_RG_UNIFORM_PATCHES.md) controls the dependence on the period.

## 5. A consequence for actual microscopic tests

Fix a microscopic positive-half vector $R_K$ of norm at most one orthogonal to $\mathcal V_{D,K,T}$. Take a representative on that half and let $\nu_{R,K}$ be the complex measure of the chosen patch obtained by inserting $\Theta R_K$ in the original Wilson integral and marginalising to the patch. Test functions pair with it by reflection. For gauge invariant $R_K$ the measure is invariant under the site gauge action on the patch. Thus in computing its total variation the bounded tests can be gauge averaged without changing the integral or increasing their supremum. The same applies to the retained marginal, using the joint kernel law. By (2) with $p=0$,
$$
       \sup_{\substack{\|R_K\|_*\leq1\\ R_K\perp\mathcal V_{D,K,T}}}
                 \|\nu_{R,K}\|_{\rm TV}
                      \leq C_{T,\sigma} L^{-\sigma j}\; .
 \tag{8}
$$
The supremum is over invariant representatives. A null representative contributes zero by reflection positivity. The absolute measure in (8) is taken after the exterior expectation, so no absolute norm of the microscopic representative $R_K$ is needed. The weight bound can be chosen separately for each required power. There is in fact a stronger estimate with the same form of right hand side. If $\mu_{j,K,T}$ is the unmarked patch marginal, then
$$
              \left\|\frac{d\nu_{R,K}}{d\mu_{j,K,T}}\right\|_\infty
                            \leq C_{T,\sigma} L^{-\sigma j}\; .
$$
Indeed (2) applies on the whole unit ball of $L^1(\mu_{j,K,T})$. Gauge averaging is contractive there. The density is the conditional expectation of $\Theta R_K$ given the chosen patch. On a retained grid the conditional expectation uses the joint law. This assertion controls the conditional response even on rare sets of strictly positive probability.

## 6. An equivalence for the original continuum question

Let $X$ be a fixed finite polynomial product in the half, with its prescribed microscopic representatives $X_K$. More generally take a finite linear combination of such products or an admitted mixed list with the relevant joint Gram limits. Choose a common infinite-volume sequence and a fixed native output centre in the half. Define a patch trial at $K$ by an arbitrary gauge invariant function of a fixed finite set of original links about the centre in lattice units. For a fixed finite radius $r$ take all links in the radius-$r$ box. For $p\geq0$ let $\mathcal B_{r,p,K}$ be the ball of these trials of supremum at most $L^{pK}$. Then
$$
 \boxed{\displaystyle
 \|(1-P)[X]\|
  =\inf_{r,p}\limsup_{T\to\infty}\limsup_{K\to\infty}
             \inf_{F\in\mathcal B_{r,p,K}}
                      \|X_K-F\|_{*,K,T}\; .}
 \tag{9}
$$
For the lower bound fix $r,p$ and use (2) for its fixed $D$. The right hand error is at least the distance to that finite ordinary span minus a vanishing error. At fixed $D$ the distance has the successive physical limit by the finite Gram calculation with the independent limiting basis. Nondegeneracy in the final Gram matrix ensures invertibility for all sufficiently large $T$ and sufficiently late cutoff at those $T$. This proves the lower bound by the distance to the closed span.

Conversely take any finite ordinary trial in that closed-span approximation. Its microscopic representatives use a fixed finite stencil. Their real supremum is bounded by a fixed power of $L^K$ by [P, lines 1393–1397](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1393) and the bounded initial inverse on the bare finite section. Increase $p$ slightly to absorb its constant. Take the original Gram limits and approximate the closed projection by finite trials. This proves the upper bound. The same proof gives the same value with lower limits in place of the upper limits.

For a retained patch the corresponding statement uses $\widehat F=\mathbb E(F(V_j)\mid U)$ with supremum bound on $F$ of $L^{pj}$, taking $K\to\infty$ first, then $j\to\infty$ and finally the period limit. For the converse use [P's auxiliary representatives](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1399) whose coefficients at $j$ grow at most as a fixed power by the same backward bound. Their pullbacks approximate any one fixed ordinary trial in reflection norm by the argument of [the single retained probe](OPE_RG_EXTERIOR_TEST.md#3-recovery-by-a-single-retained-probe).

In particular applying (9) to all pairs at one fixed pair of positions gives an equivalent completeness problem with **arbitrary bounded local functions of the raw links**, with any fixed power allowed for each tolerance. Both the patch radius in lattice units and the power must be chosen before taking the continuum limit. This order is essential. A power bound with its exponent diverging with $K$ has not been proved sufficient. The equivalence establishes the ordinary expansion for every vector approximable in this way. It does not show that every separated pair can be so approximated.

[The fixed-power example](OPE_RG_FIXED_POWER_LIMIT.md) proves that the infimum over patch radii and powers in (9) cannot in general be replaced by a minimum. The [conditional witness theorem](OPE_RG_CONDITIONAL_WITNESS.md) uses the stronger mean bound of (1) directly for the retained-patch trials and the measured signed row.

## 7. A growing number of microscopic Wilson links

For the following class one can allow the support itself to grow. Let $\mathcal C_K$ be an admissible ensemble of W with fixed permitted representation types, cutoff $K$ and recorded level $q=q(K)$, satisfying the hypotheses for the numerical divisors there. Work about a fixed native centre with a fixed reflection margin. Assume that the total length $P_0$ in **microscopic** bonds is at most $c K$ and that the paths and centre can be joined in a connected support of at most $c' K$ sites. Neither the number of shapes nor their being rescalings of a single shape is used. The physical radius tends to zero. The following argument applies also to signed sums of such terms when the sum of the absolute numerical coefficients outside the W divisions is at most $e^{c''K}$.

We claim (2) with $j=K$ for this class, with $D$ allowed to depend on the displayed constants. Do not use the growing patch as the arbitrary Borel input of Section 2. Its density comparison constant would then depend on its size. Instead use the full analytic character of each word.

First check the divisions. For $K'=K-j_q>0$, [W, lines 3533–3548](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3533) writes the log factor as its microscopic lengths times the mass parameters plus one parameter per corner. The individual step bounds there are bounded by a common constant for the prescribed finite representation types and allowed couplings. The mass parameters therefore cost $C\sum_{i\geq1}L^{-(i-1)}$ and each summed corner parameter costs at most $C K'$. But a corner starts a segment with at least $L^{K-q}\geq L^{K'}$ microscopic bonds. Summed over the ensemble the number of corners is at most $P_0 L^{-K'}$. Thus the product of inverse divisors has modulus bounded by
$$
               \exp\big(C P_0(1+K' L^{-K'})\big)\leq e^{C' P_0}\; .
$$
This uses W's perimeter and corner convention. Division by an additional small expectation would require its own bound. For an undivided microscopic word the division estimate is unnecessary.

On a fixed complex chart a single traversal or its inverse has matrix norm at most a constant of its representation and the chart, by exponentiation of the bounded infinitesimal generators. Real factors are unitary. Trace normalisation and multiplication bound the entire product by $\exp(CP_0)$. Repeated readings of an actual link use the same variable. The connected support charge costs at most $\exp(Cc' K)$. In particular the rooted mixed-chart norm at the original grid is at most $L^{p' K}$ for a fixed $p'$, including the numerical sum over choices. Regard the result as one invariant scalar slot. All labels in a given term have already been contracted.

In applying Sections 3–4, the support of a single initial record now has size $O(K)$. The geometric bound at the first substitution contains the linear-in-size cost of [P, lines 668–677](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L668), already paid by the incoming exponent. The active arguments are counted by the size, and the initial microscopic support is at distance $o(1)$ in physical units from the centre. Two reflected alternatives are disjoint at late cutoff. Subsequent terms retain their determining paths and use the same one-root norm. The control stencils still depend only on the chosen fixed $D$. Thus the proof from (6) onwards applies unchanged. For every fixed desired power $\sigma$ a single finite ordinary space through $D$ gives that power of accuracy in reflection norm.

This is a simultaneous shrinking regime for actual cutoff words. It does not exchange the limits by first removing the cutoff at a fixed physical contour. A contour of fixed positive perimeter has order $L^K$ microscopic bonds, outside the hypothesis. The argument therefore proves no saturation statement for a loop of fixed positive diameter.
