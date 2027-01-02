# Long-range order of Polyakov loops for compact connected simple gauge groups

This working proof derives a weak-coupling two-point bound in the four-dimensional periodic Wilson construction. The proof uses the continuum manuscripts listed below and the separated-line argument of PR #31. The group and the representation are fixed before the target coupling is made small. The new arguments have not been independently reviewed.

## Result

Let $G$ be a compact connected simple Lie group of dimension $D$ in the fixed faithful unitary realisation of [W's Wilson action](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84-L91). Fix an irreducible unitary representation $\pi$ of $G$ of dimension $d$. For a quotient use a representation of the quotient. Write $\chi_\sigma=\operatorname{Tr}\sigma/d_\sigma$ for normalised characters. The action uses the real part of the normalised trace in the fixed realisation, regardless of the probe.

Fix the physical time circumference $\beta=2uL^{m_T}$ and the reference spacing $a=uL^{-q}$, where $u>0$, $m_T,q$ are nonnegative integers and $m_T+q\ge1$. Take an admissible odd blocking factor $L$ of the Wilson construction with $\Lambda_*\ge2$. In particular $L\ge195$. Use its tuned bare coupling $g_0(K,\bar g)$ and fine spacing $uL^{-K}$ in every box. Write $S=Ma$ with $M$ even, $M\ge4$ and $S\ge\beta$. All boundary conditions are periodic. Spatial displacements below are in units of $a$.

Let $H_x$ be the holonomy once round time at $x$ and $Z_\sigma(q)$ the level-$q$ divisor for the straight time circuit on the equal-period four-torus $C_\beta$ of side $\beta$. Use this same number at all sites and on all spatial geometries for fixed $K,\bar g$. Put

$$
 X_x=\frac{\chi_\pi(H_x)}{Z_\pi(q)},\qquad
 G_{K,M}(r)=\mathbb E_{\beta,S,S,S}\operatorname{Re}(X_0\overline{X_r})\;.
$$

Spatial inversion and translation make $\mathbb E X_0\overline{X_r}$ real. The trivial probe has constant pair one and is understood to have divisor one.

**Theorem.** For the continuum construction specified below and all sufficiently small fixed $\bar g>0$,

$$
 \inf_M\ \liminf_{K\to\infty}
 \min_{0\ne r\in(\mathbb Z/M\mathbb Z)^3}G_{K,M}(r)
 \ \ge\ \frac{79}{96d^2}\;.
$$

Take subsequential cutoff limits at fixed spatial size, then subsequential limits as $M\to\infty$. The cutoff limits exist along subsequences on the nonzero reference grid at every admissible size and, for sufficiently large sizes, uniformly after interpolation on $\|x\|_\infty\ge4$. The subsequent volume limits exist along further subsequences, locally uniformly on this exterior region. In every such limit there is a direction-independent plateau

$$
 P=\lim_{\|x\|_\infty\to\infty}G_\infty(x)
 \ \ge\ \frac{79}{96d^2},\qquad
 \frac{79}{97}\le\frac{P}{G_\infty(e_1)}\le1\;.
$$

The ratio tends to one uniformly over the choices of subsequences as $\bar g\downarrow0$. It is also the successive limit of the ratio of **bare** pair expectations, since the divisors cancel exactly. The smallness threshold may depend on the fixed geometry. For $SU(2)$ in the defining representation the absolute bound is $79/384$.

**Interpretation.** For nontrivial central character, multiplying all time bonds crossing one time slice by a central element leaves every plaquette weight invariant and multiplies $X$ by that character. Thus $\mathbb E X=0$ in the periodic box. For centre-neutral probes, including all probes of centreless groups, a positive full pair plateau alone cannot diagnose spontaneous centre breaking. Noncompact groups fall outside W's normalised Haar construction. The assertion leaves open uniqueness, extremal phases and the transition temperature.

### Inputs and proof strategy

We extend the [conditional theorem of PR #31](https://github.com/MathePhysics/4D_Wilson_Loop_RG/pull/31) at [revision b41d5cc, §§2–6 and Appendix A](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/b41d5cc78838e8ae1f1b255f3297a4fa85528c3c/drafts/polyakov/polyakov_deconfinement.tex#L71-L599). Sections 2–4 derive the three inputs of its §2.2, with the character identity and constants appropriate to $G$. Sections 5–6 give the transfer and limit arguments, including the changes needed for complex characters. In particular the sufficient estimates in its Appendix B are **not** inputs. We use the results and intermediate estimates of the following local manuscripts as mathematical inputs. The identifiers are SHA-256 prefixes of the versions used.

| Source | Results used | Revision |
|---|---|---|
| [W, Wilson loops](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex) | Coupling flow, marked induction, scalar and insertion estimates, identity at the stop, locality between ensembles | `1bf5cbc5a99f` |
| [C, Core](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex) | Coefficients on covers, local constants, minimum action and its symbol | `2b869710b3b3` |
| [S, Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex) | Action comparison, operation groups and flat values | `f90db4af640e` |
| [I, Infinite volume](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex) | Restriction to a shorter period and the intermediate estimates in the proof of the pressure proposition | `996397d8c7d1` |

Only equal-period cubes enter the RG argument. The PR uses transfer on the original Wilson measure to change their shape. In particular no continuum theorem on an anisotropic torus is presumed.

## 1. Parameters common to all the cubes

Write $M_{\rm W}$ for W's block parameter, $h=\log\bar g^{-2}$, and $\mathcal P(h)$ for a polynomial with positive coefficients which can increase from line to line. Constants may depend on the construction and the fixed array, uniformly in $K,\bar g$ and the spatial size. Fix the finite list consisting of $\pi,\bar\pi$, all irreducible constituents of $\pi\otimes\bar\pi$ and their conjugates. Use the maximum of their [representation constants](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L148) and the same construction for every subensemble. Straight circuits have chord–arc constant at most two. [W's level threshold](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4289) is zero for the whole list once $\bar g$ is small.

For a fixed level $t$ write $k_t=K-j_t$, $D_t=L^{j_t-t}$ and $N_t=2L^{m_T+t}D_t$. Thus $D_t$ is one level-$t$ bond and $N_t$ the period of $C_\beta$, in stopping units. By [W's stopping identity and flow bounds](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L905-L969), with grid exponent two,

$$
 D_t=L^3 M_{\rm W} R_{k_t-1},\qquad
 j_t=t+O(1+\log h),\qquad D_t\asymp h^2,\qquad
 g_{k_t}^{-2}=e^h+O(1+j_t)\;.
$$

Indeed $R_{K-n}$ rounds $(\log(e^h+b'n+C_W))^2$ upwards to a power of $L$. Testing the stopping inequality at $t+\lceil3\log_L h\rceil+C$ first bounds $j_t$ from above. Substitution in the equality gives the two-sided estimate. We will take $t=q,Q$ and $K>j_Q$, where $Q=q+s$ with $s$ fixed in §3.

We need a local estimate also for steps arbitrarily far from the stop. For $1\le i\le K$ set $x_i=e^h+K-i$. The running and reference inverse squares at $i-1,i$ are comparable to $x_i$. The [tube parameters](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L623-L632), [class parameters](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1221-L1228), [amplitude](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3143-L3156) and [replacement majorant](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3522) give, for a fixed $B$ and any fixed $A>1$,

$$
 R_{i-1}\le C(\log x_i)^2,\qquad
 \mathfrak a_i=\max(\tau_{i-1}^2,2\rho_i)
       \le C x_i^{-1}(\log x_i)^B,\qquad
 (M_{\rm W}R_i)^2\bar{\mathfrak e}(g_i)\le C_A x_i^{-A}\;.
 \tag{1}
$$

In the last estimate the logarithmic powers multiply $\exp[-c(\log g_i^{-2})^{p_\star}]$, with [W's $p_\star=2p_1-28>9$](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5525-L5527). Summing $(e^h+n)^{-A}$ over $n\ge0$ gives $S^{\mathbf R}(\bar g)\le C_A e^{-(A-1)h}$. In particular $\sup_i\mathfrak a_i+S^{\mathbf R}(\bar g)\le e^{-h}\mathcal P(h)$. The local version of (1) is essential when the length of a test circuit depends on $i$.

## 2. Positivity of straight-line divisors (H1)

Fix $1\le i\le k_q$, put $n=K-i$ and $t=n-3-\log_L(M_{\rm W}R_{i-1})$. The increments of $\log_L R^{[n+1]}$ are zero or one. Hence $n-\bar q(n)$ in W is nondecreasing, $t\ge q$ and $j_t\le n$. In particular $i\le k_t$ even when the stopping function has a plateau.

Choose one sufficiently large integer $H$ depending only on the marked margins in [I, restriction to a shorter period](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3425-L3473). Use the cubes of periods $2uL^{H-t+l}$ for $l=0,1,\ldots$. Their physical exponents may be negative. In stopping units the exponents are $H+l+j_t-t$. At each $j\le k_t$ one level-$t$ bond is $A_j=L^{K-j-t}\ge L^3M_{\rm W}R_j$, by the stopping identity and $R_j\le LR_{j+1}$. The side is $2L^{H+l}A_j$. This verifies the grid divisibilities and the uniform lifting margin of I, including at $j=k_t$.

**Which coefficients occur.** I restricts the original trajectory. In particular $\hat g_j^{-2}=e^h+b'(K-j)+C_W$ even at the last retained order. Both the equation $L^{N_0-1}=R_{j-N_0+1}$ and the logarithmic cutoff defining $N'_j$ in [W's depth](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L832-L839) are unchanged, including indices before zero. Thus $N_j=\max(N_0+1,N'_j)$ is unchanged. In the proof of I the two regular families agree on lifting small domains before the new subtraction. The collection uses the same older scales and equal division over sites. For each family of bound $B_j$, comparison with arbitrarily large covers gives error at most $C_*M_{\rm W}^6 C_9B_j e^{-\delta_4 N^{(j)}/4}$ in its moment, where $N^{(j)}$ is the side in step units. This fits [C's reference tolerance](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L8767-L8783) with reference length half the side, whose exponent is $-\delta_4 N^{(j)}/8$. Consequently the two original subtractions are admissible at every step and the empty mass is preserved. For the marked induction the lifted objects are local arcs. The large squares defining the line densities on these covers have a common cofinal tail with W's squares. By [I's marked argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3457-L3469) and [W's step factor](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3390-L3398) the coefficient per **pre-step** traversal in direction $v$ is therefore the same on all these cubes, namely

$$
 b_{i,v}=\kappa^{(i)}_v/\Pi_i+
       \mathbf1_{\mathbf R}(i)\mu^{\mathbf R}_{i,v}\;.
$$

This identification uses the induction inside I's proof, before its final absolute bound.

For any character in the list use the circuit through the origin. Time reversal fixes its base and reverses the circuit, sending the normalised character to its conjugate. The signed permutation and conjugation identities of [S](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5794-L5809) therefore make even a complex character's flat reading real. For this character let $V_{j,l}$ be the marked density divided by the empty density at the identity field on the trivial label after $j$ steps on cube $l$, prior to line division. At order zero $V_{0,l}=1$. The [real operations of S](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5794-L5809) apply since the trace is gauge invariant. In [W's flat factorisation](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4373-L4401) a singleton's nonempty deviations vanish at the reference field and the leading character is one. Thus $V_{j,l}$ is real and nonzero. The [step identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3466-L3478) on the same cube cancels all earlier exponents. The pre-step length is $pL^l$ with $p=2L^{H+4}M_{\rm W}R_{i-1}$. There are no corners, and

$$
 \frac{V_{i,l}}{V_{i-1,l}}=\exp(pL^l b_{i,v}+E_l)\;.
$$

Put $P'=pL^{l-1}$ and $U_i=M_{\rm W}R_i$. The circuit has isolation one eighth of its length. The [ordinary](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3401-L3410) and [operation](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3443-L3449) remainders give

$$
 |E_l|\le C_L\mathfrak a_i LP'e^{-c_L'P'}
       +C U_i\bar{\mathfrak e}(g_i)P'e^{-cP'/U_i}
 \le C_L'(\mathfrak a_i+U_i^2\bar{\mathfrak e}(g_i))\;.
$$

The [ordinary coefficient bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3355-L3362) and its operation counterpart bound $p|b_{i,v}|$ by $C_H R_{i-1}(\mathfrak a_i+\bar{\mathfrak e}(g_i))$. By (1) we can impose $|E_l|<\pi/(L+1)$ and $p|b_{i,v}|<\pi/2$ simultaneously for all $i,K,l$.

Reality gives integers $z_l$ with $\pi z_l=pL^l\Im b_{i,v}+\Im E_l$. At $l=0$ the strict bounds give $z_0=0$. At successive covers $|z_{l+1}-Lz_l|<1$, so all $z_l$ vanish. Divide by $pL^l$ and let $l\to\infty$ at fixed $K,i$. Thus $\Im b_{i,v}=0$. Every straight-line step factor on the original cube is positive. By [W's conjugation covariance](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4359-L4368) $Z_{\bar\sigma}(q)=Z_\sigma(q)$, also at level $Q$. This proves H1 and fixes the sign ambiguity which reality on odd covers alone would leave.

## 3. The pressure at fixed physical period (H2)

Let $Z(C)$ be the Wilson integral with product Haar probability. A fixed factor per plaquette cancels from $\Delta_K=\log Z(C_\beta)-L^{-4}\log Z(C_{L\beta})$. We claim

$$
 0\le\Delta_K\le
 \left(\frac{3D}{2}-\frac{D}{2L^4}\right)h+O(\log h)\;.
 \tag{2}
$$

The final fixed-period statement in I gives boundedness at fixed coupling. To obtain (2) we use the [proof of its pressure proposition](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3475-L3569) with the following uniformities. Stop **both** cubes at $k=k_q$ and put $N=N_q$, $x=g_k^{-2}$, $h_x=\log x$, $\delta_x=x^{-1/2}$. By §1, $h_x=h+o(1)$ and both terminal sides $n=N,LN$ are comparable to $h_x^2$. These are ordinary W cubes, even if $m_T+q=1$.

**Vacuum term.** Write $-E_n$ for the constant in the trivial-label exponent. After the identity subtractions have been restored, [C's local constant](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22600-L22611) is additive over cubes, and the empty operation on this label adds no second-class constant. On undoing the restoration, the small regular domains have multiplicity $L^4$ upstairs. The other domains give the exponential tail in [I's vacuum calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3488-L3494). For the uncollected terms of age $b=k-i$, [C's collection depth](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L14976) implies $L^b\le Cx$ and the per-root cost is $O(x^{-\kappa_0/2})$. Thus

$$
 |E_N-L^{-4}E_{LN}|
 \le C\sum_{b\ge0}(NL^b)^4 e^{-cNL^b}
       +CN^4x^{4-\kappa_0/2}=o(1)\;,
$$

since $\sum_{L^b\le Cx}L^{4b}=O(x^4)$ and $\kappa_0\ge13$. No constant grows with the number of retained steps.

**Reduction to the minimum action.** Let $H_n(V)$ denote the fine Wilson action without the coupling at the regular minimiser for terminal field $V$. Write $Z_n$ for the original cube integral with terminal side $n$. The [reduction in I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3495-L3519) gives

$$
 e^{E_n}Z_n=(1+o(1))
    \int_{\{xH_n(V)\le h_x^{10}\}} e^{-xH_n(V)}\,dV
 \tag{3}
$$

on the weak branch, with $dV$ product Haar probability. Here are the scale checks for changing I's growing-index limit to the present one.

* The [large-field estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3715-L3729) costs $\exp(C n^4(1+h_x)-c h_x^{p_\star})=o(1)$ relative to the trivial mass. Its lower bound after restoring $E_n$ is $\exp[-O(h_x^9)]$ and the nonclassical exponent is $O(n^4)$. This pays for the discarded action tail. The [action comparison](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L89) gives maximum terminal defect at most $C\delta_x h_x^5$ on the retained set. Conversely the weak minimiser and its averages there pass the terminal tests, since $h_x^5=o(h_x^{p_0})$ and the intermediate plaquette bound has the square of the relative spacing.
* The second family and uncollected contributions are bounded by $Cn^4\sum_{b\ge0}(x+b'b)^{-(\kappa_0-6)/2}=o(1)$, using the unchanged reference line. For the first family, ages above $B\log n$ cost $Cn^4L^{-\beta' B\log n}=o(1)$ with the fixed positive decay exponent $\beta'$ of I and sufficiently large fixed $B$. The other ages have sides $n_i=nL^{k-i}\le n^{1+B\log L}$. The action subtractions cost $O((1+\log n)h_x^{10}/x)$, and the nonlifting tail costs $O(n_i^4e^{-cn_i})$ per layer.
* For each remaining lifted domain the [box gauge](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L4972) and [regular pair criterion](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L9551) used in I apply with field and current numbers bounded by $\eta_i=Cn_i\delta_x h_x^5$. The analytic pair $(e^{ia_0 zA},zJ)$ in that gauge stays in the fixed regular domain for $|z|\le c/\eta_i$, with $a_0$ the fine spacing in I's units. The Cauchy increment is $O(\eta_i)$ times the summable domain weight. The sum is $\delta_x\mathcal P(h_x)=o(1)$. All tests hold for the fixed enlargement $L$ as well.

These bounds use only the displayed size relations, the tube bounds and geometric sums ending at the common stop. In particular there is no requirement that $k$ grow with $h$.

**Gaussian comparison.** We detail how the nonextensive power of $x$ arises. Use [I's tree coordinates and determinant](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3520-L3554). Tree fixing leaves four group-valued returns and $3(n^4-1)$ further links, with product Haar measure. At fixed returns write $Y$ for the latter link coordinates relative to the seam configuration. The [tree fillings and commuting approximation](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5314-L5349) give $\|Y\|_2\le Cn^4\delta_x h_x^5$ on (3), and the returns are within $C(n^2\delta_x h_x^5)^\alpha$ of a commuting tuple for fixed $\alpha>0$.

At commuting returns let $H_{YY}$ be the flat Hessian in the fixed-return coordinates. Commuting returns give commuting unitary adjoint matrices, hence a common eigenbasis over $\mathbb C$. This uses no lift of the returns to commuting elements of a covering group. By [W's flat fields](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5029) and [C's momentum symbol](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1544), in each adjoint colour the momenta are $(2\pi l+\theta)/n$ with twist $\theta\in[-\pi,\pi)^4$. Put $v_\mu=e^{ip_\mu}-1$, $\lambda=v^*v$ and $B=\operatorname{diag}(\phi_\mu^{-1})$ in C's notation. For $p\ne0$ the transverse determinant with the gradient divisor has logarithm

$$
 f_k(p)=\log\frac{\det_{v^\perp}(B-Bvv^*B/(v^*Bv))}{\lambda}
       =\log\frac{\det B}{v^*Bv}\;.
$$

The symbol estimates in I give $f_k=4\log|p|+O(1)$ near zero and derivative bounds $C_j|p|^{-j}$ through order six, uniformly in the prefix. Smooth to $-4\log n$ inside $\pi/(2n)$ with transition ending at $\pi/n$. The integral changes by $O(n^{-4})$ and the sixth derivatives have $L^1$ norm $O(n^2)$. Thus the shifted grid sum differs from $n^4$ times the zone average by $O(1)$, since $n^4 n^2\sum_{l\ne0}|nl|^{-6}=O(1)$. Remove one nearest mode per colour **after smoothing**. This costs $O(\log n)$ and every remaining mode is outside the changed region, uniformly even as $\theta\to0$.

For clarity, the gradient divisor comes from the determinant-one change of variables given by the pinned gradient and the complementary coordinate links. Projecting the links off the pinned gradient gives Gram determinant $\det(D_0^*D_0)^{-1}$ for pinned gradient $D_0$. Deleting the $4D$ return coordinates costs $O(\log n)$ by the polynomial inverse from tree paths. The pinned Laplacian and the retained gradient spectrum interlace the full Laplacian with bounded index shift. Likewise the compression of the Hessian off the pinned gradients to the projected $Y$-space and the retained transverse spectrum omit only $4D$ dimensions each. Both lists being compared have polynomial upper and inverse bounds, by the fixed-return differentiated fillings and curl comparison in I. Interlacing therefore changes the log sums by $O(\log n)$ without a lower bound on the omitted twisted eigenvalues. With the bar denoting zone average,

$$
 \log\det H_{YY}=Dn^4\overline f_k+O(\log n)\;.
$$

The [integration bounds of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3555-L3567) are uniform here. The holomorphic move of [C](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L6937) gives polynomial derivative bounds through order three independently of $k$ because the squared plaquette estimate cancels the fine volume. Thus the relative Hessian error is $O(\delta_x^\alpha\mathcal P(h_x))=o(n^{-4})$ (decrease $\alpha$ to at most one), also on any fixed polynomial enlargement of the $Y$-ball. The Haar density correction is $1+o(1)$ after extracting the density at zero on every link.

For the upper estimate minimise at fixed returns over the closed ball and integrate the majorising Gaussian over the whole space. The first variation into the ball is nonnegative. For the lower estimate restrict the four returns to balls of radius $x^{-1/4}n^{-A}$ near identity. At $Y=0$ only commutators remain, so $xH_n(0)\le Cn^{4-4A}$. Nonnegativity and the polynomial second derivative bound give $|\nabla H_n(0)|\le n^{O(1)}\sqrt{H_n(0)}$ in the $Y$ directions. On $xY^t H_{YY}Y\le6Dn^4$ for the identity Hessian, $\|Y\|\le\delta_x n^{O(1)}$, so a fixed large $A$ makes both constant and linear costs $o(1)$. This region has Gaussian probability at least $1/2$ and lies inside (3) for large $h$. The returns cost at most $D h_x+O(\log n)$ in the negative logarithm of the lower bound.

The real Gaussian dimension is $3D(n^4-1)$. For one-link Haar density $j_{\rm Haar}$ at zero put $B_k=3\log j_{\rm Haar}+\frac{3D}{2}\log(2\pi/x)-\frac{D}{2}\overline f_k$. It is identical for the two cubes. Consequently

$$
 \frac{D}{2} h_x-O(\log n)
 \le \log Z_n+E_n-n^4B_k
 \le \frac{3D}{2} h_x+O(\log n)\;.
$$

Subtract $L^{-4}$ times the **lower** estimate at $LN$ from the upper estimate at $N$. The volume terms cancel, proving the upper bound of (2). For the lower bound, positive axial transfer makes $\log\operatorname{Tr}T^s/s$ nonincreasing in the side $s$ in fine steps. Increase the four sides successively. This proves (2).

Take $C_\Delta=3D/2$ for sufficiently large $h$. This is possible because $L$ is fixed and the coefficient in (2) is strictly smaller. Write $c_L=L/(L-1)$, choose $s\ge1$ once so that $m=8L^s\ge16c_L^4 C_\Delta$, and put $Q=q+s$. Then $\lambda=4c_L^4 C_\Delta/m\le1/4$. For $SU(2)$ one can take $s=1$.

## 4. Reflected arrays on the cube (H3)

### The signed test

Decompose $\pi\otimes\bar\pi=\bigoplus_\sigma m_\sigma\sigma$ and put $w_\sigma=m_\sigma d_\sigma/d^2$. The weights sum to one and $w_{\mathbf1}=d^{-2}$ by Schur's lemma. Use a single construction covering $\pi,\bar\pi$ and the finitely many constituents, with $c_{\mathcal C}$ replaced by the maximum of their representation constants. Define $Y_{\sigma,x}=\chi_\sigma(H_x)/Z_\sigma(q)$ and $Y_{\mathbf1,x}=1$. For $y=x+r$ put

$$
 F_{xy}=\operatorname{Re}(X_x\overline{X_y})
 -\frac12\sum_\sigma w_\sigma\operatorname{Re}(Y_{\sigma,x}+Y_{\sigma,y})\;.
$$

At a common field, replacing all divided insertions by their bare characters gives exactly

$$
 \operatorname{Re}(p_x\overline{p_y})-\tfrac12(|p_x|^2+|p_y|^2)
 =-\tfrac12|p_x-p_y|^2,\qquad p_x=\chi_\pi(H_x)\;.
$$

This holds even for a flat field with noncentral holonomy. For $SU(2)$ in the defining representation the two weights are $1/4,3/4$, giving precisely the PR test.


### Geometry and estimates

Write $A_{xy}=\operatorname{Re}(X_x\overline{X_y})$. For $r=e_1,e_1+e_2,2e_1$ use a full-time cell with spatial widths $\beta/2,\beta/2,\beta/(2L^s)$ and thin axis perpendicular to $r$. In level-$Q$ units the widths are $L^{m_T+Q},L^{m_T+Q},L^{m_T+q}$. Put the first line one such unit from each lower face. Since $1+2L^s<L^{m_T+Q}$, both lines are interior. Spatial reflections tile $C_\beta$ with $m$ copies, indexed by $v$. The $2m$ sites are distinct on the periodic grid, including across the last face. For $A$ we need only $r=e_1$. We will show

$$
 0\le\mathbb E_{C_\beta}\prod_v F_v
       \le [e^{-h}\mathcal P(h)]^m,\qquad
 0\le\mathbb E_{C_\beta}\prod_v A_v\le C_s\;.
 \tag{4}
$$

For either real observable the full array is the product of a half-array with its reflection, so positivity follows by spatial reflection on the original lattice. The assertion does not require positivity of any individual signed factor.

### A common stopping measure

Expand the real parts using conjugate characters, with the equal divisors from §2. Each monomial is a disjoint ensemble $\mathcal D$ of at most $2m$ lines, possibly empty. The absolute coefficient sum per cell is at most two for $F$ and one for $A$. Use the same stop $k=k_Q$ for every choice. Write $a_*=D_Q$ and $N=N_Q$. The minimum separation is at least $a_*$, and every line has length $N$. Both are of order $h^2$ with constants independent of $K$. At order $i\le k$ both lengths scale by $L^{k-i}$.

For a line $\alpha$ of character $\chi_\sigma$ define $c_\alpha=Z_\sigma(Q)/Z_\sigma(q)$. The factors through $k$ agree, since the step coefficients are independent of the reading level. There are no corners. The sum of pre-step lengths from $k+1$ through $k_q$ is at most $N/(1-L^{-1})$. Hence (1) and the coefficient bounds in §2 give

$$
 |\log c_\alpha|\le C N(\sup_i\mathfrak a_i+S^{\mathbf R})
 \le e^{-h}\mathcal P(h)\;.
$$

The sites need only be on the level-$Q$ lattice. The level-$q$ number used here is the fixed divisor from the origin, even at off-grid sites.

Apply [W's identity at the stop](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3577-L3595) **before** its approximation by a coarse character. On the trivial label write

$$
 T_{\mathcal D}(V)=\left(\prod_{\alpha\in\mathcal D}c_\alpha\right)
 e^{E_{\mathcal D}}S_{\mathcal D}(V),\qquad
 S_{\mathcal D}(V)=\sum_{\mathfrak B} Q_{\mathcal D}(\mathfrak B)
 w_{\mathcal D}(\mathfrak B;V)\;.
$$

Here $E_{\mathcal D}$ is the accumulated scalar remainder, $\mathfrak B$ runs over compatible families, $Q_{\mathcal D}$ is the reference gas exclusion factor and $w_{\mathcal D}$ is the normalised closed contraction. The empty family gives the product of characters of the fine minimiser. For the empty ensemble put $T_\varnothing=1$. In this notation the divided expectation is

$$
 \mathbb E_{C_\beta}\prod_{\alpha\in\mathcal D}
 \frac{\chi_{\sigma_\alpha}(H_{x_\alpha})}{Z_{\sigma_\alpha}(q)}
 =\int T_{\mathcal D}(V)\,d\mu_K(V)+R_{\mathcal D},\qquad
 d\mu_K(V)=\frac{\varrho_{\ell_0}(V)}{\sum_\ell Z_\ell}\,dV\;.
 \tag{5}
$$

The unmarked measure is independent of $\mathcal D$ and has mass at most one. For the empty ensemble $R_\varnothing=1-\mu_K(1)$. By [W's remainder sum](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3491-L3523) and [insertion totals](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3782-L3807),

$$
 |E_{\mathcal D}|+I_*(\mathcal D)\le e^{-h}\mathcal P(h)\;.
 \tag{6}
$$

Indeed $P/r=8$ for a single circuit, the level-$Q$ length is fixed and the total stopping length is at most $2mN$. In $I_*$ the ratio of the test threshold to the smaller analytic radius costs only powers of $h$, $\bar\rho\le e^{-h}\mathcal P(h)$ and the wrapping series is bounded. The cross term uses (1) with separation at least $a_*$. Applying the [weighted history bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3715-L3729) with the [weights in W's term estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3813-L3838) now gives

$$
 |R_{\mathcal D}|\le C_m\exp(C_m h^9-c h^{p_\star})\;.
 \tag{7}
$$

Here the relative large-field estimate multiplies $Z_{\ell_0}/\sum Z_\ell\le1$ and the bounded factors from (6) and the level change. Thus the same denominator is retained for every term of the signed product.

### Deletion for a finite family of winding circuits

For every one of these ensembles and every $V$ on the support of $\mu_K$ we claim

$$
 \left|T_{\mathcal D}(V)-\prod_{\alpha\in\mathcal D}T_{\{\alpha\}}(V)\right|
 \le \mathcal P(h)e^{-c h^2}\;.
 \tag{8}
$$

First, the [scalar step identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3464-L3470) cancels each one-line remainder in $E_{\mathcal D}-\sum_\alpha E_{\{\alpha\}}$. By the [ordinary cross bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3090-L3094) and [operation cross bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3443-L3449), the difference has modulus at most

$$
 C_m LN(\sup_i\mathfrak a_i+S^{\mathbf R})
 \sum_{b\ge0}L^b e^{-c a_*L^b}
 \le\mathcal P(h)e^{-c' h^2}\;.
$$

The fixed rate in the operation **cross** bound matters here. The weaker rate involving $R_i$ in the individual line remainder would not give this estimate.

In $S_{\mathcal D}$ and separately in the singleton sums retain the noncross groups whose networks stay within distance $a_*/3$ of their own line, in stopping units. In [the exclusion exponent](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3316-L3326) retain precisely clusters of retained groups carried by one line. Denote the resulting sums by $S^0$. For $h$ large the tubes are separated by more than the incompatibility range and by more than two units. [Locality between ensembles](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4799-L4814) therefore gives a bijection in both directions for the retained groups on each line, with identical insertions, compatibilities and cluster weights. A retained cluster excludes only on its own line. Thus compatible families are Cartesian products, the exclusion exponents add and the closed traces multiply at the same field. This proves the exact identity

$$
 S^0_{\mathcal D}(V)=\prod_{\alpha\in\mathcal D}S^0_{\{\alpha\}}(V)\;.
$$

No simultaneous ordering of cross insertions on different lines is used. They are among the discarded groups and W's [projective bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1212-L1219) controls their closed contractions.

For any of the sums under comparison let $u_g$ be the sum of $e^{\theta(W)}\|Y_W\|$ over discarded groups, in W's insertion norm, and $u_c$ the absolute sum of discarded reference cluster weights. The [weighted species bounds](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1265-L1279) give, for a fixed geometric constant $C_0$,

$$
 u_g\le A^\times+I_{\rm wr}+
 e^{-\nu a_*/(3C_0M_{\rm W})} I_*\;.
$$

Here $A^\times$ is W's cross total and $I_{\rm wr}$ the wrapping part of $I_*$. They are bounded by $\mathcal P(h)e^{-c h^2}$ by the separation and period, respectively. There are no surviving attached groups on $\ell_0$. A discarded deviation born at $i$ has a network joining a traversal to distance at least $L^{k-i}a_*/3$ in its formation units. Its diameter is bounded by $C_0M_{\rm W}\sigma(W)$ by [W's network bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4797) with the [operation covering constant](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1329-L1338) included in $C_0$. The extra $e^{\nu\sigma(W)}$ in the deviation bound pays precisely this loss.

A discarded reference cluster of nonzero weight either leaves its tube or connects different carriers through a chain of incompatible groups. Cross insertions have zero scalar reference activity by [W's reference gas convention](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3135). The network diameter in pre-step units is at least $La_*/3$ in the two remaining cases. Apply the [ordinary diameter tail](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3159-L3171) at every pre-step traversal. For clusters containing a new operation group use [the operation root bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3452-L3457) even when the chosen root is ordinary. Thus

$$
 u_c\le 2mLN\left(C\mathfrak a_k e^{-cLa_*}
                         +C e^{-c h^{p_\star}}\right)\;.
$$

For families of retained groups the change in the exclusion factor costs at most $e^{u_c}-1$ times its absolute majorant. Families with a discarded member cost at most $e^{u_g}-1$ times the retained family majorant. By [W's absolute family estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4825-L4852),

$$
 |S-S^0|\le e^{I_*}(e^{u_c+u_g}-1),\qquad
 |S|,\ |S^0|\le e^{I_*}\;.
$$

Apply this first to the ensemble and then telescope the at most $2m$ singleton factors. Equation (6) bounds all other factors. Restoring the scalar difference estimated above and the identical products of $c_\alpha$ proves (8). This argument only uses separation of distinct carriers. A circuit need not lift to a closed loop on a cover.

### Cancellation before averaging

Let $p_{\sigma,x}(V)$ be the character of the time holonomy of the fine minimiser at $V$. By (6), the level change and the nonempty-family bound $e^{I_*}-1$,

$$
 |T_{\{(\sigma,x)\}}(V)-p_{\sigma,x}(V)|\le e^{-h}\mathcal P(h)\;.
$$

Use the value one for a constant slot. For $p_x=p_{\pi,x}(V)$ compare the two holonomies after carrying the second to the first base point. The resulting closed relative holonomy is an ordered product of conjugated plaquettes on a strip, by successively adjoining plaquettes along a spatial path and around the periodic time direction. The two end connectors coincide by periodicity. Both traces and the norm of the relative holonomy minus identity are gauge invariant. The strip contains at most $2L^s a_*N L^{2k}$ plaquettes. By [W's background bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3686-L3702) each defect is at most $C\varepsilon_k L^{-2k}$. Telescoping unitary products and using the fixed representation's local Lipschitz bound gives

$$
 |p_x-p_y|\le C_\pi L^s a_*N\varepsilon_k
       \le e^{-h/2}\mathcal P(h)\;.
$$

The same argument applies to every reflected path. No holonomy is required to be close to the identity.

In (5) first replace each $T_{\mathcal D}$ by the product in (8). Because the cells have disjoint slots the resulting signed sum factors into one sum per cell at this **same** $V$. In each sum replacing singleton readings by minimiser characters costs $e^{-h}\mathcal P(h)$, and the resulting value is $-|p_x-p_y|^2/2$. Thus after integration and (7) the absolute signed product is bounded by

$$
 [e^{-h}\mathcal P(h)]^m+
 2^m\mathcal P(h)e^{-c h^2}
 +2^m C_m\exp(C_m h^9-c h^{p_\star})\;.
$$

Both additive errors are $o(e^{-mh})$ since $m$ is fixed before $h\to\infty$. Increasing the polynomial proves the first part of (4). For $A$ the absolute coefficient sum is one per cell and (5)–(7) bound each divided product by a fixed constant. This proves the second part.

## 5. From the cube to the thermal pair

We give the reduction to the transfer estimates of the [PR](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/b41d5cc78838e8ae1f1b255f3297a4fa85528c3c/drafts/polyakov/polyakov_deconfinement.tex#L158-L429). Write $u_0=d^{-2}$ and suppress $K,M$ where unambiguous.

### The common reference

Cut the time circle at two opposite site slices. There are $2L^{m_T+K}$ fine time steps. Given the tangential boundary links, the two halves have reflected conditional laws and are independent. If $B$ is the half-line transport in the first half, contraction with the reversed reflected half gives

$$
 \mathbb E\chi_\sigma(H_0)=
 \frac1{d_\sigma}\mathbb E\sum_{a,b}
 \left|\mathbb E[\sigma(B)_{ab}\mid\text{boundary links}]\right|^2\ge0\;.
$$

The sum is invariant under changes of frames at both endpoints. By §2 and the trivial summand,

$$
 U=\sum_\sigma w_\sigma\mathbb E\operatorname{Re}Y_{\sigma,0}\ge u_0,
 \qquad \mathbb E F_{xy}=G(y-x)-U\;.
 \tag{9}
$$

Only translation invariance is used to obtain the same $U$ for the three displacements in one box.

### Replication and the pressure loss

For the fixed faithful action representation $\iota$, the kernel on two paths $P,Q$ is proportional to $\exp(c\operatorname{Re}\operatorname{Tr}\iota(PQ^{-1}))$, $c>0$. It is a real positive Gram kernel by the absolutely convergent expansion into characters of $\iota^{\otimes l}\otimes\bar\iota^{\otimes j}$ with nonnegative coefficients. It therefore gives both the positive axial transfer (convolution, commuting gauge projection and the two identical half weights) and the plaquette split for diagonal transfer. These facts hold for every global form of $G$.

For a box $B$ write $p(B)=\log Z(B)/|B|$ in physical volume. Holding the other sides fixed, let $z(t)=\log\operatorname{Tr}H^t$ for the axial transfer $H$ and $b_\beta$ the number of fine steps in $\beta$. Then $z(t)/t$ decreases and is at least $\log\|H\|\ge[z(Lb_\beta)-z(b_\beta)]/((L-1)b_\beta)$. Thus replacing any side at least $\beta$ by $L\beta$ bounds the original deficit from $p(C_\beta)$ by $c_L$ times the new deficit, since the deficit for that side set to $\beta$ is nonnegative. Applying this four times gives

$$
 0\le\beta^4[p(C_\beta)-p(B)]\le c_L^4\Delta_K\;.
$$

For $B=(\beta,S_1,S_2,S_3)$ with all $S_i\ge\beta$ and real cell test $J_0=F$ or $A$, [the slab argument of PR §4.2](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/b41d5cc78838e8ae1f1b255f3297a4fa85528c3c/drafts/polyakov/polyakov_deconfinement.tex#L249-L296) now gives

$$
 |\mathbb E_B J_0|^m
 \le e^{4c_L^4\Delta_K}\mathbb E_{C_\beta}\prod_v (J_0)_v\;.
 \tag{10}
$$

Indeed, in each direction repeat an even number $f_i r_i$ of slabs, where $f_i=\lfloor S_i/\beta\rfloor$ and $(r_1,r_2,r_3)=(2,2,2L^s)$ up to permutation. For slab kernel $V$ of width $w$ in fine units, Cauchy–Schwarz against $H^{t/2}$ bounds the square of the one-copy trace divided by $(\operatorname{Tr}H^t)^2$ by $\operatorname{Tr}(V^*V H^{t-2w})/\operatorname{Tr}H^t$. Hölder on the squared overlaps of the two eigenbases gives the even-copy version with $(V^*V)^l$ and $H^{t-2lw}$. This leaves an empty interval in each direction. Shorten each side to $\beta$ using $\operatorname{Tr}(A_0^{f_i}H^{t-f_i b_\beta})\le(\operatorname{Tr} A_0)^{f_i}(\operatorname{Tr} H^t)^{1-f_i b_\beta/t}$ for the positive period kernel $A_0$. After taking the $(\prod f_i)$-th root, the successive nonnegative pressure increments have coefficients $\beta^4\prod_{j>i} S_j/(f_j\beta)\le4\beta^4$. This proves (10), including nonintegral ratios $S_i/\beta$.

Consequently, with $g=G(e_1)$, $b=g-G(e_1+e_2)$ and $\delta=g-G(2e_1)$, (4), (9) and (10) give

$$
 \max_{r=e_1,e_1+e_2,2e_1}|G(r)-U|\le\epsilon
   =\mathcal P(h)e^{-(1-\lambda)h},\qquad
 g\le B_h=C_s e^{\lambda h}\;.
 \tag{11}
$$

The same unsigned upper bound holds for $g_{\rm rect}$ along the short side of the spatial rectangle $(2S,S/2,S)$ when $S\ge2\beta$. In particular $B_h\epsilon\to0$. We may take $\epsilon\le u_0/2$.

### The separated-line infrared bound

Write $X^{(1)}=\operatorname{Re}X$ and $X^{(2)}=\operatorname{Im}X$. Then $A_{xy}=\sum_{\alpha=1}^2 X_x^{(\alpha)} X_y^{(\alpha)}$. For longitudinal direction $i$, $J=M/2$ and transverse angle $p$, define $F_i(n,p)=\sum_z e^{-ip\cdot z}G(ne_i+z)$ for $1\le n<M$. With $T=H^{L^{K-q}}$ and $V_{\alpha,p}=M^{-1}\sum_z e^{-ip\cdot z}X_z^{(\alpha)}$ on one spatial slice,

$$
 F_i(n,p)=\frac{\sum_\alpha\operatorname{Tr}
 (T^{M-n}V_{\alpha,p}T^n V_{\alpha,p}^*)}{\operatorname{Tr}T^M}\;.
$$

The summed spectral weights are nonnegative. Reflection symmetrises them in the two eigenvalues. Thus $F_i$ is nonnegative, convex and decreasing up to $J$. In particular $|G(r)|\le g$ on separated grid sites, $0\le b,\delta\le2\epsilon$ and $g-6b\ge U-11\epsilon$. Write $\langle\cdot\rangle$ for the uniform transverse momentum average. Define

$$
 D_i(p)=F_i(1,p)-F_i(2,p),\qquad
 w(p)=\frac1M\sum_{t:(t,p)\ne0}
 \frac1{2-2\cos t+\sum_{j\ne i}(2-2\cos p_j)},\qquad
 W=\langle wD_i\rangle\;.
$$

Here $t,p_j$ run over multiples of $2\pi/M$ modulo $2\pi$. We have $\langle D_i\rangle=\delta$. The numerical Laplacian inversion of PR §3 and the shell estimate of §5.1 apply to this summed array, since their only inputs are the above symmetries, convexity, spectral profiles and positivity. For every nonzero reference displacement,

$$
 G(r)\ge g-6b-12W,\qquad W^2\le\|D_i\|_\infty\delta\;.
 \tag{12}
$$

Here is the numerical argument, including the zero mode. Complete the array $C$ by setting $C(0)=g$ and $C(r)=G(r)$ elsewhere. For each axis $i$ let $B_i(z)=C(z)-C(e_i+z)$ on its transverse plane. Then $B_i(0)=0$ and $|B_i(z)|\le b$. Indeed, for $z\ne0$ use any nonzero coordinate of $z$ as longitudinal direction. The difference inserts $1-\cos p_i$ in the transverse sum by reflection. Bound the remaining phase by one and the nonnegative transform by its first slice. This gives $b$.

For fixed $i,p$ set $H(n)=F_i(n,p)$ at separated indices and $H(0)=H(1)$. The positive cycle Laplacian $A(n)=2H(n)-H(n-1)-H(n+1)$ vanishes at zero, equals $D_i(p)$ at $\pm1$ and is nonpositive elsewhere. Its positive and negative masses are both $2D_i(p)$. Let $\lambda_i=2-2\cos k_i$ and $\Lambda=\sum_i\lambda_i$ for the full momentum $k=(k_i,p)$. Restoring the transverse plane gives

$$
 \lambda_i\widehat C(k)=\lambda_i\widehat B_i(p)+\widehat A(k_i)\;.
$$

Sum over $i$, divide by $\Lambda$ off zero and compare the inverse at zero and at $r$. The constant mode cancels.

* **Plane contribution.** Let $K_i$ invert $\lambda_i/\Lambda$ with value zero assigned at zero frequency. Its slice at longitudinal position zero is nonnegative by the transverse heat kernel representation of $\lambda_i/(\lambda_i+\Delta_\perp)$ for $k_i\ne0$. Its slice mass is $a_M=1-1/M$ and its origin value is $c_M=(1-M^{-3})/3$ by symmetry. Off the plane $K_i-\delta_0$ is harmonic, as its Laplacian is supported on the plane. The first hitting distribution is a probability kernel on the finite torus, so each off-plane slice has absolute sum at most the boundary norm $a_M+1-2c_M$. This also bounds the on-plane norm of $K_i$. At the origin the convolution costs only $(a_M-c_M)b$ since $B_i(0)=0$. Together the two evaluations cost at most $(2-2/M+M^{-3})b\le2b$.
* **Longitudinal contribution.** For $p\ne0$ the one-dimensional inverse of $\Lambda$ lies between zero and $w(p)$ by heat kernel positivity and Fourier inversion. Its convolution with $A$ has modulus at most $2w(p)D_i(p)$, so comparing two evaluations costs at most $4w(p)D_i(p)$. For $p=0$ the inverse gives $H$ minus its mean. A symmetrised nonconstant transfer profile on the separated indices is proportional to $\cosh((J-n)t)$ for $t>0$. Its drop from $j$ to $j+1$, divided by its first drop, is at most $(2J-2j-1)/(2J-3)$ by monotonicity of $\sinh x/x$. Summing to $J-1$ gives a total drop at most $(J-1)^2D_i(0)/(2J-3)\le4w(0)D_i(0)$, using $w(0)=(M^2-1)/(12M)$ from the cycle Green function. Constant profiles cost zero. Thus each axis costs at most $2b+4W$.

For the second bound in (12) write $A_*=\|D_i\|_\infty$ and assume $A_*\delta>0$, the other case being immediate. The zero term is at most $\min(A_*/M,M\delta)/12\le\sqrt{A_*\delta}/12$. For $p=2\pi l/M$ with centred integer indices and $s'=\|l\|_\infty\ge1$, the sine bound gives

$$
 w(p)\le\frac M{16}\sum_{j\in\mathbb Z}\frac1{j^2+(s')^2}
 \le\frac{11M}{48s'}\;.
$$

For $s'\ge2$ bound the sum by $(s')^{-2}+\pi/s'$. For $s'=1$ keep $0,\pm1$ and bound the remaining tails by $2\int_1^\infty(1+x^2)^{-1}\,dx$. The normalised $D_i$-mass of shells one through $j$ is at most $\min(\delta,4A_*j(j+1)/M^2)$. Use $1/s'=\sum_{j\ge s'}1/(j(j+1))$ and split at $n=\lfloor M\sqrt{\delta/(4A_*)}\rfloor$. The nonzero part costs at most

$$
 \frac{11M}{48}\left(\frac{4A_*n}{M^2}+\frac{\delta}{n+1}\right)
 \le\frac{11}{12}\sqrt{A_*\delta}\;.
$$

This proves (12). In particular the full zero frequency cancels but the transverse zero mode remains. Bounding $\delta$ alone would leave a possible loss of order $M\delta$.

### Midpoint control for the complex probe

Here we verify precisely the extension of [PR Appendix A](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/b41d5cc78838e8ae1f1b255f3297a4fa85528c3c/drafts/polyakov/polyakov_deconfinement.tex#L528-L599). Fix $M$ and a subsequence with $g\to g_M$. Put $b_K=L^{K-q}$, $N_f=Mb_K$. Let $F_K(n,p)$ now denote the transverse Fourier sum on the **fine** grid, with $n$ still in reference units and $p$ per fine step. The average uses $N_f^{-2}$. Its trace formula replaces $M$ by $N_f$ in the Fourier normalisation and uses the fine axial powers $N_f-nb_K,nb_K$.

Use the PR's diagonal layers $x_i+x_j$ for $i\ne j$, with column $x_i$. The Gram split above uses real features (the kernel is real) with bounded norm at fixed cutoff. The tangential time holonomy acts by the two real multiplications $X^{(\alpha)}$. Hence the layer operator $S_d$ and commuting column shift $U_d$ obey the same reflection identity $S_d^*=S_dU_d^{-1}$, and $T_d=S_d^2U_d^{-1}\ge0$. On the spatial cube $B$ the denominator is $\operatorname{Tr}(T_d^{N_f/2}U_d^{N_f/2})$. In a joint eigenbasis the numerator coefficients apart from phases are sums $\sum_\alpha|X^{(\alpha)}_{ab}|^2$. Therefore the absolute endpoint sum is

$$
 B_\diamond=\frac{\sum_\alpha\operatorname{Tr}
 (T_d^{N_f/2-b_K}X^{(\alpha)}T_d^{b_K}X^{(\alpha)})}{Z(B)}
 \le\frac{Z(B')}{Z(B)}g_{\rm rect}\;.
$$

Indeed the untwisted numerator closes with periods $M(e_i-e_j),J(e_i+e_j)$ in reference units. Adding twice the latter generator to the former gives $2Me_i$. Axial transfer in $j$ has height $J$ and a closing shift of $J$ in $i$. Dropping the closing and displacement phases in the summed spectral weights gives the ordinary rectangle $B'$ above. Equal volumes and the pressure bound give $\log^+ B_\diamond\le C(1+h)M^3$.

For clarity, the rest of the midpoint estimate uses the **sum** throughout. At real mesh points take $H_K(u',v)=G(ve_i+(J+u'+v)e_j)$. The axial interpolation in $u'$ has absolute bound $g$. In $v$ a mesh increment advances two layers and one column, so the phases of $S_d^{b_K(J+u'+2v)}U_d^{-b_Kv}$ are fixed on the nonzero spectrum, including for odd starting layer. Interpolating the moduli gives bound $B_\diamond$ by log convexity. These bounds apply on strips with real parts of magnitude below $J/4$ while the other coordinate is real of magnitude at most $J/8$, for $J\ge256$.

Thus the compactness and double Chebyshev argument in Appendix A applies to $H_K$ itself. The coefficients in units of $J/8$ are bounded by $4\max(1,g,B_\diamond)2^{-\max(n,l)}$, summable on the pair of ellipses of parameter $5/4$ after multiplication by $(5/4)^{n+l}$. For the resulting $f(w)=H(-w,w)$ on $|w|\le J/64$ one has $\log^+|f|\le C(1+h)M^3$. The axial interpolation in $i$ agrees on the common dense real mesh in the overlap, so $|f|\le g_M$ for $|\operatorname{Re} w|>1$ there. Since $g_M\ge u_0/2$, the same harmonic majorant on $|\operatorname{Re} w|\le2$, $|\operatorname{Im} w|\le J/128$ gives $\sup_{|w|\le J/256}|f(w)|\le e g_M$ for $M\ge M_0(h)=C_0(1+h)$. Indeed the horizontal boundary cost in the logarithm is at most $C_d(1+h)M^3$, multiplied on the inner half by at most $2\sqrt2 e^{-\pi J/2048}$. Increase $C_0$ to include $S\ge2\beta$.

For mesh shifts $|t_K|\le1$ tending to $t$, put $Q_K=|1-e^{ib_K t_Kp_i}|$. The even moments against $F_K(J,p)$ are the central differences of the summed pair. Split $t_K$ into $l$ equal rounded mesh steps and a remainder of modulus at most $l/(2b_K)$. The phase triangle inequality in $L^{2r}$, followed first by $K\to\infty$ at fixed $r,l$ and then by $l\to\infty$, gives

$$
 \limsup_K\langle Q_K^{2r} F_K(J,p)\rangle
 \le |t|^{2r}(-1)^r f^{(2r)}(0)
 \le e g_M(2r)!(256|t|/J)^{2r}\;.
$$

The first inequality is along an extraction giving $f$. The remainder difference tends to zero by uniform mesh convergence and the short-step stencil lies in the disk for large fixed $l$. The final bound is independent of the extraction. Since $Q_K\le2$ and $M$ is fixed, summation using $e^x\le2\cosh x$ for $x\ge0$ gives, for $\alpha>0$, $\alpha\ge|t|$ and $\rho=1/512$,

$$
 \limsup_K\langle e^{\rho JQ_K/\alpha} F_K(J,p)\rangle\le (8e/3)g_M\;.
 \tag{13}
$$

This avoids assuming either component has a positive lower bound on its own.

## 6. The infrared moment and successive limits

At fixed $M$ extract a cutoff limit $G_M$ of the finite separated reference array using (11). Write $W_M,\delta_M$ for its corresponding values. For $M\ge M_0(h)$ the symmetrised fine transfer profile at longitudinal distance $1\le n\le J$ is a mixture of

$$
 R_n(v)=\frac{v^{n-1}+v^{2J-n-1}}{1+v^{2J-2}},
 \qquad 0\le v\le1\;,
$$

with total mass $F_K(1,p)$ at each momentum. Here $v$ is the ratio of the smaller to the larger eigenvalue of the reference transfer. Use $0^0=1$. For $t_K=\alpha=1$, splitting at $-\log v=\rho Q_K/2$ gives

$$
 Q_K^2\sum_{n=1}^J nR_n(v)
 \le \rho^{-2}(32+16e^{\rho JQ_K}R_J(v))\;.
$$

On the fast side sum $2nv^{n-1}$ and use $1-v\ge\rho Q_K/4$ for $Q_K>0$. On the slow side $R_n\le1$ and $e^{\rho JQ_K}R_J\ge e^{\rho JQ_K/2}$. Integrating and using (13), for distinct axes $i,j$ and $C_1=\rho^{-2}(32+128e/3)$ we obtain

$$
 2\sum_{n=1}^J n[G_M(ne_j)-G_M(ne_j+e_i)]\le C_1g_M\;.
 \tag{14}
$$

Set $h_i(z)=G_M(e_i+z)-G_M(2e_i+z)$ for transverse $z$. If $z\ne0$, take its largest component, of absolute length $n$, as longitudinal direction $j$. By reflection and $|\cos p_i-\cos(2p_i)|\le3(1-\cos p_i)$ we have $|h_i(z)|\le3[G_M(ne_j)-G_M(ne_j+e_i)]$. There are at most $8n$ offsets per shell. Thus $\sum_z|h_i(z)|\le\delta_M+12 C_1g_M$. For $M<M_0(h)$ positivity of $D_i$ gives $\sum_z|h_i(z)|\le M^2\delta_M\le2 C_0^2(1+h)^2\epsilon=o(1)$. As $g_M\ge u_0/2$, a single $C$ suffices in $\|D_i\|_\infty\le Cg_M$ for the limiting arrays. By (12),

$$
 \sup_M\limsup_{K\to\infty} W_{K,M}
 \le\omega=\sqrt{2CB_h\epsilon}=o(1)\qquad(\bar g\downarrow0)\;.
 \tag{15}
$$

Indeed at fixed $M$ one can extract first along a limsup of $W$ and then along the finite array. The volume supremum is outside the cutoff limit.

Choose $\bar g$ small enough for $\epsilon\le u_0/96$ and $\omega\le u_0/192$. Equations (9)–(12) and (15) give the uniform successive lower bound

$$
 u_0-11\epsilon-12\omega\ge\frac{79}{96}u_0\;.
$$

Keeping $U$ in (12) gives $G(r)/g\ge6(U-\epsilon-2W)/g-5$ for separated sites. The numerator in the fraction is eventually positive at each fixed $M$. Using $g\le U+\epsilon$ and then $U\ge u_0$ gives in every successive grid limit the lower ratio

$$
 1-\frac{12\epsilon+12\omega}{u_0+\epsilon}
 \ \ge\ 1-\frac{18}{97}=\frac{79}{97}\;.
$$

The expression decreases in both errors on this range. Its deviation from one tends to zero uniformly, and $|G(r)|\le g$ gives the upper bound.

### Independence of direction

Extract a spatial subsequence on the countable grid. The axial function $A_\infty(n)=G_\infty(ne_j)$ decreases to some $P$, independent of the axis by symmetry. The transverse difference in (14) tends to zero as $n\to\infty$ in the volume limit by nonnegativity and the uniform bound on finite partial sums. For a fixed integer transverse $z$, the phase triangle inequality in the transverse spectral $L^2$ norm bounds $A_\infty(n)-G_\infty(ne_j+z)$ by $\|z\|_1^2$ times the unit transverse difference. Hence $G_\infty(le_j+z)\to P$ for every such $z$.

For $1\le n\le l$ the nonnegative transform $F_j(n,p)-F_j(l,p)$ on boxes with $J\ge l$ bounds the absolute pair difference at any transverse offset by the axial drop. Pass to infinite volume at fixed $n,l,z$ and let $l\to\infty$. This gives

$$
 |G_\infty(ne_j+z)-P|\le A_\infty(n)-P\;.
$$

The right side is independent of $z$, so choosing a largest component proves convergence on the entire grid.

### Real displacements

To pass between grid sites use (13) for general shifts. For $2\le n\le J$ split at $-\log v=\rho Q_K/(2\alpha)$. The fast part obeys $Q_K^2 R_n\le32\alpha^2/(\rho^2(n-1)^2)$ by maximising the exponential bound. The slow part is at most $16\alpha^2 e^{\rho JQ_K/\alpha}R_J/(\rho^2 J^2)$. Integrate and send $\alpha\downarrow |t|$ after the cutoff limit, including $t=0$. We get

$$
 \limsup_K\langle Q_K^2F_K(n,p)\rangle
 \le C_1g_M |t|^2/(n-1)^2\;.
$$

For fine longitudinal length $y$ with $n\le y\le J$, Fourier inversion, Cauchy–Schwarz and monotonicity thus bound the change under any transverse mesh shift $|v|\le1$ by $\sqrt{C_1}B_h|v|/(n-1)+o_{K,M}(1)$. The remainder tends uniformly to zero at fixed $M$ since a sequence violating this bound admits a subsequence with fixed axes and $n$, convergent shifts and convergent $g$. For longitudinal changes $1<y\le y'\le J$ the absolute change is at most $B_h(y'-y)/(y-1)$ by positivity of the difference transform and convexity of the axial function.

These bounds imply compactness after multilinear interpolation on $\|x\|_\infty\ge4$ for each sufficiently large $M$, using shortest representatives and reflection at the seam. After the cutoff limit the local Lipschitz bounds are independent of $M$. A compact exhaustion gives a further locally uniform volume limit agreeing with the grid limit. For $n=\lfloor\|x\|_\infty\rfloor\ge4$ round a largest coordinate towards zero first, then the two transverse coordinates. The difference from the resulting integer pair value is at most $(1+2\sqrt{C_1})B_h/(n-1)$ in the limit. This vanishes at large physical separation for fixed $\bar g$. Hence all real directions have the same plateau and the asserted bounds follow.
