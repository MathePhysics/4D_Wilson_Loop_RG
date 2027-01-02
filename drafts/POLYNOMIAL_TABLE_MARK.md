# One bounded table at a time

This working proof checks whether one can avoid expanding a bounded table of F's measurements into products. There are two separate facts. The last chord noise allows approximation of an entire table on a growing retained patch by one analytic mark. For a bounded microscopic packet, however, the separation where this argument is inexpensive already makes the identity a good absolute approximation. The second fact limits what the first can give towards polynomial cyclicity.

## 1. Applying P to a growing retained patch

Use a retained grid $p$ of [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L345) with spacing $a_p=L^{-p}$. Use the same compatible grids for the matching. Let $F$ be any gauge-invariant function of modulus at most one on a connected box of $m\le C p^{1/16}$ links at this grid. It can in particular be a bounded stochastic table after integrating its private seeds. Write $\widehat F$ for its conditional expectation given the microscopic field under P's forward kernels. The alphabet, decision rule and number of computations producing $F$ are unrestricted. The link count concerns the support of the resulting function.

We refine the [fixed-patch proof](OPE_RG_FIXED_PATCH.md#2-eliminating-arbitrary-dependence-on-the-local-links) at its approximation of the conditional density. Put $N=\lceil p^{3/4}\rceil$ and let $Q_N$ be the Haar projection onto polynomials in entries and conjugates of total degree at most $N$. Write $D_N$ for its dimension. Then
$$
 \log D_N\le C m\log(2+N),\qquad
 \|Q_NF\|_{\rm chart}\le \sqrt{D_N}\,e^{C N}.
$$
Indeed the dimension estimate follows even by counting monomials separately in each variable. The polynomial space is invariant under independent group translations. Evaluation at a real argument has norm $\sqrt{D_N}$ by integrating the constant squared evaluation norm over Haar probability. The representation on this space is a quotient of a direct sum of tensor products with at most $N$ factors. The generator norm is bounded by $C N$ times the **maximum** Lie direction at a link, uniformly in $m$. This follows for real directions by the spectral bound on the tensor products and unitarity of the quotient, then for complex directions by splitting into real and imaginary parts. Exponentiation gives the claimed bound on the fixed charts of P. Use $\|Q_NF\|_{2,\mathrm{Haar}}\le1$. Attaching the whole box to an owner in it costs at most $e^{C m}$ in the support norm. Thus its logarithmic marked cost is $O(p^{3/4})$.

On conditioning just before the independent last chord noises their joint density relative to Haar on the patch is proportional to $e^{-V}$. Here $V$ has uniformly bounded total degree $d_0$ and satisfies
$$
           0\le V\le B=C m p(\log p)^C .
$$
Restricting each link to a ball of radius $c/\sqrt{1+X}$ about its actual centre gives a normalising mass at least $\exp(-C m\log p)$ by [P's strength lemma](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L256). This estimate matters for growing $m$. The estimate $e^{-B}$ would lose too much.

There is a polynomial of degree $k=\lfloor N/d_0\rfloor$ which approximates $e^{-x}$ uniformly on $[0,B]$ to error
$$
             2\exp[-c\min\{k,k^2/B\}] .
$$
To see this write $x=B(1-\cos\theta)/2$. The exponential is the characteristic function of the difference of two independent Poisson variables of mean $B/4$. Pair the positive and negative frequencies up to $k$ to get a polynomial in $\cos\theta$. The omitted absolute mass is at most twice $\exp((B/2)(\cosh t-1)-kt)$ with $t=\min(1,k/(2B))$, by the exponential moment. The constant case needs no estimate.

The polynomial in $V$ pairs to zero with $F-Q_NF$. The first Haar norm of that difference is at most one by orthogonal projection in second norm. Dividing by the lower bound on the mass proves
$$
           \|\widehat F-\widehat{Q_NF}\|_\infty
                        \le C e^{-c p^{1/3}}.                       \tag{1}
$$
Indeed $k^2/B\ge c p^{7/16}(\log p)^{-C}$ and $m\log p=O(p^{1/16}\log p)$. This is an estimate **after the last noise has been integrated**. It does not approximate $F$ pointwise on the retained field.

For a cell containing the backward dependence region with a fixed relative margin let $w$ be its side. Work at a retained centre, and take $w$ a compatible length with
$$
                   a_p e^{p^{4/5}}\le w\le w_0
$$
for a fixed sufficiently small $w_0$. By the finite-weight matching and the reflected integral in [the OPE manuscript](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L500), there is one signed polynomial column $\Phi_K(v)$ through any fixed available weight $D$ such that
$$
 \mathfrak n_{K,T,w}(\widehat F-\Phi_K(v))
 \le C e^{-c p^{1/3}}
       +C_D(1+p)^{C_D}e^{C_D p^{3/4}}
                           (a_p/w)^{D+1/4} .                        \tag{2}
$$
The bounds are for late cutoffs at fixed $p$, with the usual cutoff upper limits and compatible periods. Coefficients may be fitted at the working cutoff. At fixed $p$ one can extract the numerical column as in the fixed-patch argument.

For details introduce $Q_NF$ on the retained grid as a **single** rooted scalar slot. Its incoming norm is at most $U=e^{C_D p^{3/4}}$ by the chart estimate including support. The constants of the fixed-weight step act on the slot divided by $U$, independently of the degree inside the slot. Use $a_1=M^{-D-1/4}$, $b_1=M^{D+1/8}$ in the forward and backward calculation of the [fixed-patch note](OPE_RG_FIXED_PATCH.md#3-matching-the-whole-analytic-row-at-fixed-weight). The bound at $l$ steps to the stop at width $w$ is $C U a_1^l$. Here $M^l\asymp w/a_p$ with a fixed factor for the terminal counts. The box diameter in grid units is at most $C m$, and the backward dependence enlargement is $O((1+\log p)^2)$ by [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L368). Both are smaller than any fixed fraction of the initial reflected separation. The marked support weight already paid for the initial box. Thus the reflected copies have disjoint backward dependencies before the retained insertion, including in mixed choices against the microscopic polynomial subtractions. The exponential correction for a support spanning two copies at the initial scale absorbs the factor $U$ and the geometric unit changes. The subsequent discrepancy sum is the one in [the reflected integral](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L514). This gives the second term in (2) after taking the fixed root and paying the pressure factor. The first is the supremum bound (1). An observation with only a bound on its actual first norm would require a different estimate of its Haar projection.

## 2. The use and limitation of a reverse draw

For the choice of history in F, [its local sampling estimate](YM4_Factoriality/YM4_Factoriality.tex#L391) allows a bounded microscopic table in a box of diameter $a_p p^{1/100}$ to be tested against a distant bounded exterior by first drawing its microscopic input from the reached field. Use sampling range $p^{1/100}a_p$ up to fixed factors. The average of the table under that local draw reads $O(p^{4/100})$ reached links. This count fits Section 1. On an ordinary comparison cube an exterior separated by more than the sum of the ranges can be sampled with disjoint private seeds on polynomial patches. The integrated variation error on a fixed number of such patches is smaller than any prescribed inverse power of $p$.

In using that observation one must distinguish the following two operations.

* On the **same** history and for disjoint inputs the reverse draws allow replacement in a reflected product. For a fixed array of separated copies, expand a product of differences of a table and its predicted pullback. With independent local draws the conditional expectations of the differences are zero. The integrated error is smaller than every power, since the number of copies is fixed. Each pullback is formed by averaging the forward seeds, so in this calculation one uses local forward versions on the disjoint patches, with the error of [F's forward estimate](YM4_Factoriality/YM4_Factoriality.tex#L326). At range $p^{1/100}$ the number of required forward sites on each finer grid is at most polynomial in $p$ times an exponential in the number of intervening steps, absorbed by the exponential of the growing margin in grid units.
* Equation (2) concerns **P's** retained pullback, with its specified folded chord centres. It cannot be applied to a conditional mean from another history just by identifying their attained grid indices. In particular an unproved equality of the two laws at the selected grid is unnecessary for the following bound.

### Using a single history

For the preceding application one can instead run the polynomial-box sampling estimate on P's history itself. Here are the checks for this use. Only the estimates above the retained level are required. In [F's proof of reverse sampling](YM4_Factoriality/YM4_Factoriality.tex#L298) use the following changes.

1. Use [P, lines 336–373](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L336) for the exceptional block, the cover choices and the normalised last noise. These have the same independent chord law with a changed centre. At output index $k$ the changed chord exponent is an ordinary term of norm $C_M X_k e^{-c_M(1+\log k)^2}$ on the regular charts, including the indicated derivatives. Thus it is summable with all fixed polynomial costs in the step. The folded dependence has finite range $O_M((1+\log k)^2)$. The law of the output field still has the ordinary and mandatory expansion by [P's unmarked estimate](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L379). No accumulation of an error for changing the centre over all the links of the torus is involved.
2. For the sparse counts at grid $k$ it suffices to use $k^{31/32}\le X_k\le k^{33/32}$ after a fixed threshold, by [P, Lemma 4.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L256). The cost per occupied cell in [F, line 334](YM4_Factoriality/YM4_Factoriality.tex#L334) is then $\exp(-c k^{31/32})$ since $k^{4/64}\log k=o(k^{31/32})$. In the full-range part only the polynomial choice of the count parameter, equal to $k$, is needed. Exceeding its allowance requires order $k^{3-4/64}$ separated cells. The exponent $3-4/64+31/32$ more than pays the count of origins and the desired $e^{-c k^{3/2}}$ bound. In the component lower bound of F the repair of $O(k^{12})$ links now costs at most $C k^{12+33/32}$ in the log. This is still smaller than $k^{14}$ and fits the reserved range $k^{24}$. In the long-record sum use $k^{14}$ in place of $k^{13}$. No other use of the linear strength in this part needs a fixed leading coefficient.
3. In [F, lines 350–384](YM4_Factoriality/YM4_Factoriality.tex#L350) the lower Hessian is in strength units. The folded chord perturbation on the smaller regular chart has second derivative sum $o(X_k)$ and the other lower lists retain their weighted derivative bounds. In the band interior keep the actual folded term. Its dependence fits the band and its exponential row estimate holds with the reduced exponent of P. The same bound applies on each of the finite exceptional ratios by the initial precision and chart estimates used in P. The Hessian and the first derivatives thus give the same exponential comparison of the two halves of a regular band. The additional polynomial powers from the upper bound on $X_k$ are absorbed by that exponential.
4. On the near steps of [F, line 391](YM4_Factoriality/YM4_Factoriality.tex#L391) use a margin $c_0 p^{1/100}(a_p/a_k)^{1/2}$ in the successive grid units up to mesh ratio $p^{160}$. This fits the physical enlargement after summing. On the polynomial enlargement exclude the fixed-threshold violations first. Shorten the ordinary terms at a large power of $\log p$ and keep the folded term itself. The bad probability and exchange error are smaller than every inverse power. On the subsequent finer steps use F's full range $C k^{60}$ with the summable error of item 2. Their physical range divided by $a_p$ is $O((p+\log p)^{60}p^{-160})$. The number of finer origins is covered by the full-range probability estimate. The cutoff end is treated at its actual fixed exceptional ratio.

This gives the required separate local draws with P's retained law on a comparison cube with a polynomially large number of reached spacings. In particular the shortened period $2w$ in (2) has room. The retained pullback is exactly local by the folded rule. For a bounded microscopic packet $H$ in the prescribed box take $F$ to be its local reverse average on this shortened cube. The conditional approximation concerns the joint law including $V_p$, as in [F, line 389](YM4_Factoriality/YM4_Factoriality.tex#L389). If necessary average the rule over gauge transformations on the retained box. Indeed the exact conditional expectation of an invariant packet is gauge invariant, and the conditional first-norm error of the local average against that expectation cannot increase. The gauge average of the microscopic packet leaves its reflection vector unchanged by disjointness from all opposite-side tests.

For clarity write the sixteen factors of the short reflected array as $H_c-\widehat F_c$. In each monomial of the expansion the averaged factors can be replaced by $F_c(V_p)$ in one joint history since the backward neighbourhoods are disjoint. In the other factors draw the microscopic boxes given $V_p$ with the indicated local kernels, using disjoint seeds. This changes the integral by $O_D(p^{-D})$. Equivalently, after restoring the true individual conditional means the integrand after summing has one factor per cell equal to $\mathbb E[H_c\mid V_p]-F_c(V_p)$. Each has first norm $O_D(p^{-D})$ and supremum at most two, which suffices. Take the fixed root, restore the pressure factor and combine with (2). This proves for every $A>0$
$$
      \limsup_K\mathfrak n_{K,T,w}\big(H-\Phi_K(v)\big)
                          \le C_A p^{-A}.                          \tag{3}
$$
The order in the sampling error may be chosen after the pressure exponent. The same numerical prescription from the short cube is used in the large cell before shortening. If the table itself depends on the working probability, keep that deterministic test fixed in the array. There is no union over its outcomes.

## 3. What the identity already gives for an entire bounded microscopic table

Here is a direct check in F's original probability. Put a packet $H$, $|H|\le1$, of diameter $r$ strictly in the middle of a cell of side $w$, with $r/w$ small. Write $R=1+|\log r|$. Use $w/r\ge R^\sigma$ with fixed slack as in [F's empty-annulus estimate](YM4_Factoriality/YM4_Factoriality.tex#L831) and $w\le r^\lambda$, for a small fixed $\lambda>0$. The packet may already be the output of an arbitrarily complicated bounded decision on the microscopic links of that box. Centre by its expectation $c$ on an ordinary fixed physical working cube. On that cube,
$$
              \mathfrak n_{K,T,w}(H-c)
                    \le C R^C (r/w)^{\kappa/16},
                  \qquad 3/2<\kappa<2,                             \tag{4}
$$
in cutoff upper limit. Here and below one can use the multiplier $C$ instead of $C R^C$ for the one-arm estimate in probability itself.

We give the details on the period change for (4), since applying a long annulus estimate on a cube without room for the required enlargements can be problematic. For the application restrict to $w/r\ge\exp(R^{3/4})$, so the short cube has room in grid units for every polynomial enlargement about the packet. Instead of using the final annulus up to $cw$ with a large buffer, stop at $s=w/R^B$ with $B$ large enough for all the fixed polynomial enlargements in F. Use the centre $c$ on the **shortened** cube of side $2w$ for the root calculation. A product of sixteen centred reflected factors is then estimated by separating the first packet from the other fifteen, since their supports have distance comparable with $w$. Those factors have product bounded by $2^{15}$. The tolerated density costs $C(r/s)^\kappa$ and the excess can be taken smaller. Taking the sixteenth root and paying the shortening pressure gives (4) with a fixed power of $R$. The short cube has side at least a large polynomial number of sites even on the outermost comparison grid. This is the small-period use of the local estimates as in [F's calibration step](YM4_Factoriality/YM4_Factoriality.tex#L2081). Centre changes from this short-cube mean to the working mean cost at most the same bound by the one-cell inequality. Further changes of mean to a selected state use the fixed large-cell inequality with a single occupied subcell. For smaller ratios the estimate with a sufficiently large fixed polynomial prefactor is trivial up to $w/r=R^{B+\sigma+1}$, and for larger ratios the same construction with $s=w/R^B$ applies.

In particular for $r=a_p p^{1/100}$ and $w\asymp a_p e^{p^{4/5}}$ the identity already yields an absolute error smaller than every inverse power of $p$. Even more directly, at a positive time distance $w$ the two-arm bound of [the selected measurement note](POLYNOMIAL_SELECTED_MEASUREMENTS.md#2-a-bound-on-a-whole-outcome-partition-in-the-physical-space) gives this conclusion for the reflected column without changing periods.

The value of (1)–(3) is that they separate the cost of introducing an arbitrary decision on a growing set of retained variables from the signed propagation of one mark. Their absolute accuracy at the stated gap does not recover a nonconstant column of fixed physical size. Multiplying the estimates by a factor restoring a signal of order $(r/w)^4$ would also multiply the first error in (2). This is why these estimates do not prove the desired equality.
