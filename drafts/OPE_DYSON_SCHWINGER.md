# Dyson–Schwinger identities and the ordinary OPE

The [asymptotic OPE](OPE_YM4.md) can be applied directly to the normalised contacts of one equation insertion with any finite polynomial list. Section 1 gives the resulting expansion. Sections 2–4 discuss the distinct [fixed-separation completeness problem](OPE_CONVERGENCE.md#10-the-infinite-series-at-fixed-separation).

## 1. What the equation in the manuscript tests

For the original Wilson probability the convention of [the Dyson–Schwinger manuscript](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L117) gives
$$
 \langle(\beta XH-\operatorname{div}X) A B Y\rangle
    =\langle(XA)B Y\rangle+\langle A(XB)Y\rangle
                                    +\langle A B(XY)\rangle\; .
 \tag{1}
$$
There is no factor $g_0^2$ on the right with this normalisation. If $X$ acts near $A$ and misses $B,Y$, only the first term remains. After the prescribed product renormalisation [the continuum equation](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L369) replaces the label of $A$ by a finite combination with coefficients given by the jets of the smearing function there. The other slot $B$ is still present. In particular a contact of the **equation variable** with $A$ is distinct from a contact between $A$ and $B$.

### One equation insertion in the asymptotic OPE

Consider a pure point cluster $X=\prod_i F(P_i)(y_i)$ with $y_i=x+\rho z_i$ as in [the main note](OPE_YM4.md#1-the-question), and fixed separated point spectators $Y$. Take homogeneous labels of weights $d_i$ and extend by linearity. Use a variation $V$ of weight $w$ as in [the manuscript](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L160). Write $\mathcal D_{V,\alpha}P$ for the coefficient of $\partial^\alpha h$ after varying the specified representative and then reducing [as prescribed there](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L249). Put
$$
 X_{i\alpha}=X[i\leftarrow F(\mathcal D_{V,\alpha}P_i)]\;,\qquad
 \sigma=\sum_i d_i\;,\qquad s=\sigma+w-1\;.
$$
The varied list has weight sum $s-|\alpha|$ by [the contact dimension](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L198). Omit zero terms. Let $h$ be smooth, supported in a fixed neighbourhood of $x$ disjoint from the spectators. The distributional identity in the manuscript yields
$$
 S_{\mathcal E_V;X,Y}(h)
  =\sum_{i,\alpha}(\partial^\alpha h)(y_i)\,S(X_{i\alpha}Y)\;.
$$
The left side denotes the specified renormalised product smeared in the equation variable. This equality at distinct ordinary positions follows by restricting the distribution to that open set and using continuity of the right side there. It holds at fixed period and in the common periodic limits. Any ordinary-diagonal subtractions have disappeared in this restriction.

For a multi-index $\gamma$ and output $a$ define
$$
 B^{a,\gamma}_{V,X}(\rho)
   =\sum_i\sum_{\alpha\le\gamma}
     \frac{(\rho z_i)^{\gamma-\alpha}}{(\gamma-\alpha)!}
                         C_{X_{i\alpha}}^a(\rho)\;,
$$
where the inequality is componentwise and the derivative orders available at $i$ satisfy $|\alpha|\le d_i+w-1$. For every fixed $D$ and $\epsilon>0$,
$$
 \begin{aligned}
 |B^{a,\gamma}_{V,X}(\rho)|
   &\le C_\epsilon \rho^{d_a+|\gamma|-s-\epsilon}\;,\\
 S_{\mathcal E_V;X,Y}(h)
   &= \sum_{d_a+|\gamma|\le D}
         B^{a,\gamma}_{V,X}(\rho)\,(\partial^\gamma h)(x)
                                  S(\Phi_a(x)Y)\\
   &\quad + O_\epsilon\big(\|h\|_{C^m}\rho^{D+1-s-\epsilon}\big)\;,
 \end{aligned}
$$
with $m=\max(D+1,\max_i(d_i+w-1))$. The first constant may depend on $a,\gamma$. In the equation coordinate the test factor represents $(-1)^{|\gamma|}\partial^\gamma\delta_x$. The weight cutoff counts the derivative order as well as the output field.

**Proof.** The coefficient bound follows by multiplying the bound for the varied list by $\rho^{|\gamma|-|\alpha|}$. If $|\alpha|>D$, bound its full moment by $O_\epsilon(\rho^{-s+|\alpha|-\epsilon})$ using the expansion through the identity. Otherwise expand the varied list through weight $D-|\alpha|$. Its remainder has precisely the stated power. For a retained $a$ Taylor expand $\partial^\alpha h$ about $x$ through degree $D-|\alpha|-d_a$. The Taylor error times its coefficient costs at most
$$
 C_\epsilon \|h\|_{C^m}
 \rho^{D-|\alpha|-d_a+1}\rho^{d_a-s+|\alpha|-\epsilon}
 = C_\epsilon \|h\|_{C^m}\rho^{D+1-s-\epsilon}\;.
$$
Collecting equal derivatives gives the formula. In connected correlations apply [the partition formula](OPE_CONNECTED.md#2-the-connected-expansion) to each varied list after the connected Dyson–Schwinger identity. In the Taylor argument $d_a$ is then replaced by the total output weight of the partition.

**A test shrinking with the pattern.** For $h_\rho(t)=\psi((t-x)/\rho)$ with fixed smooth compactly supported $\psi$, keep the test jets at the individual sites. At every fixed $\rho$ the continuum identity applies before taking the short-distance limit. Directly expanding each varied list through $D$ gives
$$
 \begin{aligned}
 S_{\mathcal E_V;X,Y}(h_\rho)
 &=\sum_{d_a\le D}\left(
    \sum_{i,\alpha}\rho^{-|\alpha|}(\partial^\alpha\psi)(z_i)
                        C_{X_{i\alpha}}^a(\rho)\right)
                        S(\Phi_a(x)Y)\\
 &\quad+O_{\psi,\epsilon}(\rho^{D+1-s-\epsilon})\;.
 \end{aligned}
$$
The derivative cost cancels the weight decrease of the corresponding varied list. Substituting $h_\rho$ in the fixed-test remainder would lose powers unnecessarily. Both formulas rely on the stated contact normalisation. They make no choice of a product on an ordinary diagonal or on a Wilson path.

### Fixed separation

For the problem at fixed separation let $Q$ project off the ordinary single-field span in the reflection space. Applying (1) with the above support condition to exterior pairings gives a new projected pair with the varied first label. Nothing in this operation sets $Q[AB]$ to zero. Even for the variation giving a translation of the classical energy density, [the contact calculation](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L445) also contains derivative contacts and requires the physical differentiation convention. A proof by an equation for the gap must account for these terms and close the resulting system on the projected error.

## 2. A mixed conditional equation on the actual retained field

There is an exact use of the same integration by parts on the two sets of links in [the logarithmic-distance test](OPE_RG_LOG_DISTANCE.md#3-suppressing-the-response-on-each-moving-patch-separately). It identifies a specific quantity on which a Dyson–Schwinger estimate could settle the question.

Let $U,V$ be the retained variables on two disjoint positive-side patches, and $Z=(\Theta Y)(V_j)$ a bounded reflected exterior observation as in that test. Set
$$
                       h(u,v)=\mathbb E(Z\mid U=u,V=v)\; .
$$
At the last retained transition let $x$ be its incoming strength and $\tau$ its chord time. Use the [positive chord law of P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L345), with all old fields and seeds held fixed in a link derivative. For a unit left direction on a link $e$ of the first patch define
$$
  D_e=-L_e\log k_x
    =\frac{x}{\tau}
       \langle T_e,\Pi(V_{j,e}\widetilde Y_{\tau,e}^{-1})\rangle\; .
$$
Use the analogous notation for a link $f$ of the second patch. These are scores of the auxiliary transition, distinct from the original Wilson force in (1). Let $\kappa_{u,v}$ denote the conditional joint cumulant including the conditional law of the old fields and seeds.

For directions on different patches the conditional equations are
$$
 \begin{aligned}
       L_e h&=-\kappa_{u,v}(Z,D_e)\;,\\
       L_f L_e h&=\kappa_{u,v}(Z,D_e,D_f)\; .
 \end{aligned}
 \tag{2}
$$
Indeed the conditional numerator and denominator are integrals with the two patch chord factors inserted. The denominator is strictly positive. The exterior observation has no derivative in these links. For any insertion $G$ the quotient rule gives $L_f\mathbb E_{u,v}G=\mathbb E_{u,v}(L_f G)-\kappa_{u,v}(G,D_f)$. Apply this to the first line using $L_fD_e=0$ at fixed old data. The derivatives of the denominator provide the disconnected subtractions in the third cumulant. The same calculation follows by Haar integration by parts against arbitrary tests of the two patch variables. It does not differentiate the rough decisions of the previous grid. Independence of the two final noises at fixed old data does not imply that the cumulant in (2) vanishes after conditioning on the outputs.

## 3. A sufficient estimate, with a necessary signal for a missing component

Let $\mu$ be the patch law, $\pi=\mu_U\otimes\mu_V$ and $\epsilon=\|d\mu/d\pi-1\|_\infty$. For the fixed stencils and spacings in the signed test, [the unsigned density calculation](OPE_RG_REAL_PATCHES.md#1-setting-and-claims) gives $\epsilon=o(1)$ in the specified limits. Put
$$
 A=\|\mathbb E(Z\mid U)\|_\infty\;,\qquad
 B=\|\mathbb E(Z\mid V)\|_\infty\;,\qquad
 M=\sup_{u,v,e,f}|\kappa_{u,v}(Z,D_e,D_f)|\; ,
$$
where the supremum uses all unit Lie directions on one link from each patch. Then for a constant depending only on the patch sizes and the group,
$$
                (1-3\epsilon)\|h\|_\infty
                       \leq A+B+\min(A,B)+C M\; .
 \tag{3}
$$
To prove this, integrate the mixed derivative along paths from $u'$ to $u$ and from $v'$ to $v$ one link at a time. Compactness and connectedness give paths of uniformly bounded total length at fixed patch size. By (2),
$$
       |h(u,v)-h(u',v)-h(u,v')+h(u',v')|\leq CM\; .
$$
Average $u',v'$ independently in $\pi$. The two marginal averages differ from the true conditional means by at most $\epsilon\|h\|_\infty$ each. The full product average differs from $\mathbb EZ$ by the same bound, and $|\mathbb EZ|\leq\min(A,B)$. This proves (3).

For a detecting sequence as in [equations (6)–(8) of the two-patch note](OPE_RG_LOG_DISTANCE.md#3-suppressing-the-response-on-each-moving-patch-separately), both $A$ and $B$ are smaller than every mesh power, while $\|h\|_\infty\geq c s_j^\beta$ at a selected placement. Hence at that placement $M\geq c' s_j^\beta$. To rule out this signal it would suffice to show $M=o(s_j^\beta)$ uniformly for those tests. One could instead estimate its signed integral before taking absolute values. The identities alone give neither estimate. Further differentiation adds a conditional cumulant of higher order and, for overlapping links, derivatives of the scores.

## 4. Interpretation

[Fröb and Holland, Theorems 1–2 and discussion after Theorem 1](https://arxiv.org/pdf/1603.08012#page=5) give an asymptotic expansion and gauge identities at arbitrary fixed perturbative order. They discuss sharpening the estimates to reach convergence. [Hollands and Kopper](https://arxiv.org/abs/1105.3375) prove convergence in operator dimension at fixed loop order in massive Euclidean scalar theory. In unitary conformal theories [Pappadopulo and collaborators](https://arxiv.org/abs/1208.6449) use radial quantisation to prove convergence in a separation domain. These assertions are different from convergence in the coupling.

The arguments for asymptotic power expansions in [Shifman's treatment of inclusive processes](https://arxiv.org/abs/hep-ph/9405246) concern particular large-energy or heavy-mass expansions. They are a reason to investigate effects invisible at every fixed order. They do not imply a nonzero orthogonal complement in the present position-space construction.
