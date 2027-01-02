# Locality of the region choices in Core's forward step

Use the positive coupling on [the labelled state](YM4_Core_Labelled_Reverse.md). Lengths in the estimates for one step are in units of $a_n$ unless specified otherwise. Write $\mathcal O=\Omega_{n+1}$, $s=L M R_{n+1}$, $t=\vartheta_n/g_n$ and $\ell=\log\hat g_n^{-2}$ in that step. In particular $s\asymp\ell^r$ and $t\asymp\ell^{p_0}$. The constants can use the fixed block sizes. We work at the original unselected probability, with a bounded selector tilt allowed at the end of a probability estimate.

## A forward realisation

Starting at the full state $C_n$, take the average $M(V_n)$ and the independent soft choices for $\mathsf P$ in [the step identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13208). Given these choices, use the step gauge fixing in $D_2$. At each noncentral **site** $x$ in the block at $y$ which is fixed by this operation, the transformation $u(x)$ can be chosen so that the new fixing transport is an independent draw of density
$$
        z_n^{-1}1_{\{\|z-1\|<\varepsilon_n\}}
                       \exp[-g_n^{-2}(1-\operatorname{Re}\operatorname{tr}z)] .
$$
The fixing transport transforms by right multiplication by $u(x)^{-1}$, since $u(y)=1$. This follows from the [gauge fixing function](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7797) and the proof of the step identity. It leaves the coarse average unchanged. Use the soft decisions of $\mathsf Q$ independently at the transformed input, then form $\mathcal O$. The unintegrated fluctuation on its noncentral bonds has
$$
                 e^{ig_n A(b)}=V_n(b)V^{(n)}(b)^{-1}.
$$
Here $V_n$ now denotes the transformed field. Compute $\mathsf R$, the successive sets $\Lambda^{(i)}$, the final $\Lambda_{n+1}$ and the retained $A'$ according to [Core's regions](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12912) and [boundary change](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13265). This is the forward version of the labelled ordinary transition. For any function of both the old and new states, the change of gauge in the old integral leaves the pre-fixing frame as an independent Haar restoration. The subsequent coordinate and density identities are the ones for the unmarked term. In particular the probabilities below include the full measure of the old labels.

## A bound for the sharp thresholds

At any specified position and for $0<\delta$ small, the probability that it is a noncentral bond of $\mathcal O$ and that $g_n\|A(b)\|$ is within $\delta$ of $\vartheta_n$ or of $\vartheta_n/K_{\rm m}$ is at most $C g_n^{-\dim G}\delta$. The same estimate holds for the stored $A'$ at the threshold in the later factor $\chi^{(n)}_{\rm cpl}$.

Indeed one endpoint $x$ can be chosen in $\mathcal O$ off the next coarse lattice. If the inside endpoint is a block centre its nearest neighbours are in the same block, so the other endpoint works. Allow both choices in a union bound. Condition before the independent $\mathsf Q$ decisions, keeping the input, the plaquette choices and all gauge draws except that at $x$. The latter has Haar density at most $C g_n^{-\dim G}$ by integration on a ball of radius $c g_n$ in the fixing formula. This uses the ratio $\varepsilon_n/g_n$ in the construction. Use independent uniforms for $\mathsf Q$ and keep them fixed as well. Only boundedly many of their stencils see an edge incident to $x$: the reference readings of the cubes use the unchanged average. List the bounded number of possible outcomes on those stencils. In each resulting case containing $x$ in $\mathcal O$, the determining data are constant as the draw changes. In fact the new exterior reads no incident bond, the other old fields are fixed and the coarse averages are unchanged. Thus $V^{(n)}$ is fixed. One translated or inverted Haar variable remains in the link at $b$. A norm shell of thickness $\delta$ in the small logarithm chart has volume at most $C\delta$.

For the second assertion, at fixed $\mathcal O$ only the incident noncentral links change their fluctuation. All possibilities for $\mathsf R$ and the final $\Lambda$ are fixed by the two threshold decisions for those links with the other decisions fixed. The number of possibilities stays bounded regardless of the length of the iteration. The localised reference $V_{\mathsf Y}^{(n)}$ in the boundary change is fixed in each case, since its data too use the common coarse average and the exterior. The inverse transformation to $A'$ is a uniformly regular coordinate change in group angle units. Indeed in the transition of the smooth taper its derivative error is bounded by $C\|\mathbf H^{(n)}\|/\vartheta_n$, small by the boundary change proposition; off this transition one uses a small translation or the identity. This proves the shell estimate without conditioning on the outcome of a rare decision.

## Simultaneous large fluctuations away from the edge of $\mathcal O$

For specified distinct cubes $Q_1,\dots,Q_k$ of the grid $\mathsf r_{n+1}$ at mutual distances at least $5s$, consider the event that each contains an endpoint of a bond at distance at least $s/2$ from $\mathcal O^c$, with $g_n\|A(b)\|\ge\vartheta_n/K_{\rm m}$. Distances to the empty set are infinite. For all sufficiently small upper couplings this event has probability at most
$$
                            \exp(-c s k).                            \tag{1}
$$
This estimate is before conditioning on the final $\Lambda$ and includes configurations in which the large fluctuations will stay among the outer variables. In particular it is not an estimate under the inner law with those variables fixed.

### The weight before classifying the large fluctuations

Fix the old term, the averages, the exterior, and the outcomes through $\mathsf P,\mathsf Q$ with their actual weights. Undo the splitting over $\mathsf R,\Lambda$ and use $A$ rather than $A'$. The density, on its support, is a constant times the remaining soft factors times
$$
       \exp\{-\tfrac12 (A,\Gamma A)+\operatorname{Re}\Theta(A)\}
$$
by [the grouping of factors](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13223) and [the real step weight identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15079). In particular one must keep $\chi'_n(\mathcal O)$ at this stage. The new plaquette factors and exterior coordinates are fixed. The exterior deviation factors and the other exterior weights are unchanged by alterations more than $s/4$ from $\mathcal O^c$, since the stencil of a deviation factor has scale $M_2R_{n+1}$, the reference depends only on the fixed averages and the noncentral-to-central equation has fixed range. The block size in the construction is taken large against $M_2$. The old cutoffs and axial restrictions in the changed part are one on passing the soft decisions by [the old-field lemma](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13060). The range of the coordinates has the bound $\|A\|_\infty\le t_2=(\pi/2) C_{12}\varepsilon_n/g_n\le C t$.

For two allowed fields $A,\widetilde A$ differing at $J$ coordinates,
$$
                  |\Theta(\widetilde A)-\Theta(A)|\le C J.         \tag{2}
$$
Use the six families **before splitting off the outer arguments** in [the proof of the inner exponent estimate](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L14732). The estimates used there for these sums are for $g_n\|A\|_\infty<\varepsilon^{\rm f}$, with $\varepsilon^{\rm f}\ge 2g_n t_2$, including [the first family on all bonds](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L11500). The kernel part costs at most $C \varepsilon^{\rm f}t_2^2$ times a summable polynomially weighted domain exponential per bond. The remaining parts have the bounded-domain-sum estimates in [the inner calculation](YM4_Core_Inner_Conditioning.md#the-interaction-bound). At fixed input of this comparison the perturbed cubes stay on the same old history support almost everywhere by the same change-of-variables argument as in the real identity. The estimate does not use a derivative of a characteristic function.

### A local change of variables

First specify one candidate bond $b_l$ per cube. Centres at distance at least $s/2$ from $\mathcal O^c$ have a ball of radius $s/10$ in the region. Put $R=\lfloor s/10\rfloor$. For small fixed $\lambda>0$ let
$$
    p_e=\sum_l e^{-\lambda d(e,b_l)},\qquad
    p^0_e=\sum_l e^{-\lambda d(e,b_l)}1_{\{d(e,b_l)\le R\}} ,
$$
using the distance of initial sites in input units. For the following calculation use just the $k'$ centres to be changed. One has $p^0\le1$, $p\le2$ for large $s$, $\sum p\le C_\lambda k'$ and $\sum(p-p^0)\le C_\lambda e^{-c_\lambda s}k'$. Take $\widetilde A_e=(1-\xi p^0_e) A_e$ for a fixed $0<\xi<1/4$ to be chosen. The map is injective with volume factor at least $\exp(-C k')$. There are $O(k's^4)$ changed positions.

By [positivity and decay](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7895) on the full fluctuation space, the quadratic decrease is at least
$$
 \tfrac12(A,\Gamma A)-\tfrac12(\widetilde A,\Gamma\widetilde A)
 \ \ge\ c \sum_e p_e |A_e|^2-C k'e^{-c_\lambda s}t^2
 \ \ge\ c' k't^2
$$
when the chosen bonds exceed $t/K_{\rm m}$. In fact first use $p$ rather than $p^0$. Conjugation of $\Gamma$ by the square root of the diagonal weight changes its operator norm by at most $C\lambda$ in the sense that the norm of the difference is bounded by this quantity. This follows by row and column sums, since $p_e/p_f\le e^{\lambda d(e,f)}$. Thus the term linear in $\xi$ is at least $\xi(\gamma_0-C\lambda)\|\sqrt p A\|^2$, and the quadratic correction costs at most $C\xi^2\|\sqrt p A\|^2$. Choose $\lambda$ and then $\xi$ small. Reinstating $p^0$ costs the displayed tail by the uniform row sums and the bound on $A$. By (2), $O(k's^4)$ suffices for the other exponents. This is $o(k't^2)$ since [Core's choices](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L24119) give $2p_0>2p_1>18r+1$.

### Soft factors under the change

For each affected $\mathsf s_{n+1}$ cube the factors of $\mathsf Q$ must be passing. The cube and its four enlargements lie within $\mathcal O$ by the scale margin. For a noncentral bond in its deviation function write $E=V^{(n)}(b)(V^{(n)}_{\square'}(b))^{-1}$, so that the discrepancy is $\|\exp(ig_n A_b)E-1\|$. The [cube comparison](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13065) gives $\|E-1\|=o(\vartheta_n)$ uniformly. For $0\le u\le1$, $V=\exp(iB)$ with $\|B\|\le C\varepsilon_n$,
$$
  \|e^{i(1-u)B}E-1\|
    \le (1-u)\|VE-1\|+
          u\big(\|E-1\|+C\|B\|^2\big).
$$
Indeed interpolate the exponential between the two endpoint matrices and bound the interpolation error by its second derivative times $u(1-u)/2$. The expression in parentheses is below $\vartheta_n$ at late scales. For noncentral coordinates this argument has no edge error even where the weight is truncated. It shows that a passed factor does not decrease.

One may also bound any supplied central-link discrepancies by the following argument, which covers a stencil including such values. Write $B_b(A)=(g_n C A-h\tilde D(g_n C A))(b)$, using the map $h$ of the [linearising transformation](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7673). This is a fixed-range analytic map with a linear term and remainder with Lipschitz constant $O(\varepsilon_n)$ in the input angle on the stated ball. For $u_b=\xi p^0_b$ the change satisfies
$$
  \|B_b(\widetilde A)-(1-u_b)B_b(A)\|
      \le C(\lambda\varepsilon_n+\varepsilon_n^2)u_b
                                     + C\varepsilon_n e^{-c_\lambda s}.
$$
Here use $|p^0_e-p^0_b|\le C\lambda p^0_b+C e^{-c_\lambda s}$ within the fixed stencil. The ratio $\vartheta_n/\varepsilon_n$ is fixed. Reduce $\lambda$ so that the first error can be absorbed in the slack of the previous interpolation. Thus any affected passing soft factor decreases by at most $Ce^{-c_\lambda s}$ in absolute value. We record how to handle that error without a lower bound on arbitrary side probabilities.

Call a chosen centre marginal if some affected cube in its deterministic neighbourhood has a passing deviation factor smaller than $e^{-c_\lambda s/2}$ (decrease the exponent constant if needed). For any prescribed $l$ such separated centres the probability that all are marginal is at most $(C s^4 e^{-c_\lambda s/2})^l$. Indeed for each witness cube the event requires a pass of its independent uniform choice when the pass probability is at most $e^{-c_\lambda s/2}$. Condition before those choices, and count the possible witnesses. The neighbourhoods do not overlap. This argument does not condition on the resulting regions.

Either at least half of the specified $k$ centres are marginal, or some specified subset of at least $k/2$ are nonmarginal. In the latter bound use the change of variables at just that subset. Each changed passing factor retains a proportion at least $1-Ce^{-c_\lambda s/2}$, at cost in the log of at most $C k' s^4 e^{-c_\lambda s/2}$. The image still satisfies the same decisions with positive weight, since the other factors are unchanged and the old support conditions hold as above. We integrate the weight in the image without requiring the original large values or the nonmarginality there. At fixed data in the comparison the cost for the original event is at most $\exp(-c k't^2)$ times the full integral, by injectivity, the energy gain and the Jacobian. The region $\mathsf R$ and the final $\Lambda$ have not been fixed. The sum over the possible subsets and the $O(s^4)$ candidate bonds per cube is absorbed by lowering the positive exponent in (1). The same proof applies separately near every allowed real label. The marginal part is paid under the original step, by the uniform choice bound.

## The length of the iteration

Use the actual [region iteration](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12931), not a replacement percolation rule. Write $H_l$ for the cubes of the complement at time $l$, starting at $\Lambda^{(0)c}$, with successive additions by threshold removals and then by filling. These sets are increasing. Connectivity in the filling uses faces. Let $J$ be the first $l$ with $H_{l+1}=H_l$. With $i=K-n$ there exist constants $C,c,H_*$ such that
$$
           \mathbb P(J>H_*+u)\le C_P\exp(C i-c s u)
                                  \qquad(u\ge1).                  \tag{3}
$$
Take the upper coupling sufficiently small. The estimate uses no assumption on the diameter of a component of $H_0$.

Here are the deterministic details. A cube first added at step $l>1$ by a threshold failure has a predecessor first added at step $l-1$ at bounded grid distance, in the same face-connected component after the removal. Indeed the failing bond is next to the old complement, and would have qualified one step earlier if it already had an end there. The neighbourhood of the remaining set only decreases with the iteration. Thus at least one end lies in a cube of $H_{l-1}\setminus H_{l-2}$. The removal takes the entire touching neighbourhood of the cubes of the ends into the complement. This neighbourhood is face-connected and contains the predecessor.

A cube first added by filling at step $l>1$ lies in the bounding rectangle of a component just after the threshold substep of size at most $H_*=102^4$, increasing this constant if necessary for rounding. The filled rectangle is face-connected. If the component contains a newly threshold-removed cube, use that cube's predecessor. Otherwise it must contain a cube first added at step $l-1$. If it did not, it would have been a whole component already at the preceding threshold substep, with the same rectangle filled then. This is because an earlier component touching it by a face would still be joined to it. In either case the predecessor and the new cube are again connected and at bounded distance.

Following predecessors produces one distinct addition at every earlier step, lying in the component of the later cube. If the final addition in such a chain was by filling, the earlier cubes of the chain are all inside the small component just before the filling (use the threshold cube first when there was one). Hence after $H_*$ all additions must be by threshold failure. The argument does not assume that the filling of two nested sets is ordered.

A chain of $u$ late additions has at least a fixed fraction with witness bonds in distinct cubes of mutual distance at least $5s$. Indeed there are boundedly many added positions within a bounded cube distance of a witness and the added positions are distinct. Each witness is at distance at least $s/2$ from $\mathcal O^c$ since $\Lambda^{(l)}\subset\mathcal O^{\sim-2}$ and one end lies in its one-layer enlargement. There are at most $C_P e^{Ci}$ initial positions and at most $C^u$ paths, including the choice of the cubes of the witnesses. Estimate (1) now proves (3). The fixed large count $H_*$ has no dependence on the period or cutoff.

One iteration reads only a bounded number of layers of grid cubes. In particular one can decide whether a filled rectangle adds a fixed cube by exploring components which meet its $102$-layer neighbourhood and stopping each exploration once its extent exceeds the allowed size. This uses only a further fixed enlargement. Consequently, with probability at least $1-C e^{-cK^2}$ for the whole history, the final-region choice at each position is determined by the local flags out to distance $C s(K^2+H_*)$ in input units. This follows by taking $u=K^2$ in (3) and summing over the at most $K$ steps. This is a locality statement for the **flags**. It remains to compare the fields used to set them.

## From flags to a comparison of forward histories

Compare two copies whose microscopic inputs agree on a region. They may be dependent and need only have the correct individual marginals. Use coupled choices with the prescribed conditional law in each copy. Work in the physical coupling window at a fixed period, allowing a fixed bounded positive selector afterwards. Stop at order $n$ with $i=K-n\ge 9\log_L(2+K)$. A margin $C K^6 u L^{-i}$ in physical units is sufficient. With probability at least $1-C e^{-cK^2}$ the two histories agree on the region inside this margin in the following sense:

1. The region and operation marks, the actual link values and determining data on every layer, and the branch choices agree exactly.
2. The outer coordinates retained during the steps agree to within $\exp(-K^4)$ per coordinate. Their threshold flags agree exactly. The same tolerance holds for their copies among the pending variables. The other stage coordinates created from identical determining links and identical local choices coincide.

Use $u$ here as the fixed physical length in the mesh scale, not an iteration count. A proof by induction follows.

In a step the averages are local and the plaquette decisions and the deviation decisions use the local cube minimisers. Use identical uniforms and the fixing draws on the common blocks. Up to the bounded ranges in units $s$ the two calculations produce identical $\mathsf P,\mathsf Q$ and $\mathcal O$ and exactly matching new determining links. These links are the averages and the old exterior, not approximations made from the reference field. By [comparison (1) for a patch across layers](YM4_Core_Labelled_Reverse.md#matching-data-on-a-patch-which-crosses-several-layers), in the common interior the references differ by at most $\exp(CK-cK^6)$ when a fixed fraction of the $K^6$ margin in the step is used. The same applies to the noncentral angles $g_n A$ in the fixed chart. The threshold estimate above and a union bound over at most $\exp(C_P K)$ positions and comparisons ensure that none of the flags needed for $\mathsf R$ or for the iteration changes, except at cost $C e^{-c'K^4}$. By (3) this suffices for the comparison of $\Lambda$ in the interior, with the additional failure probability in that estimate. Indeed $s=O((1+\log(2+K))^r)$, so $s(K^2+H_*)=o(K^6)$. The inverse boundary change uses the matching regions. Its two reference fields, including the localised field for $\mathsf Y$, again satisfy the patch comparison. Smoothness of the inverse in its arguments costs at most an additional $\exp(CK)$. This proves the claimed tolerance for $A'$. The threshold comparison for $A'$ holds also in the parts to which the preceding $\mathsf R$ decisions did not apply.

In an operation, whether the recorded component is eligible is determined locally by [the definition of small and old components](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15166). A component bigger than the permitted box can be excluded by a bounded grid exploration. For a candidate in a permitted box, the earlier marks and the freeness collar lie in a fixed enlargement in grid units. Use the same orientations. At a fixed orientation the acceptance probability is $P_X$ of [the operation factors](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16303). All averaged stage decisions are local functions of the determining fields of the component, except for the use of old outer coordinates through $\chi_{\rm cpl}^{(j)}$ in [the stage factors](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15287). These factors agree by the threshold comparison at their creation, because all subsequent gauge actions on them are isometric. The same holds under the gauge integrals defining $P_X$. Conditional on acceptance, draw the stage gauges by the fixing and deviation weights normalised by their Haar integrals, using common draws. A branch with zero denominator is never selected. This gives the incoming weighted measure with $\Pi^\Theta_X$ by the gauge averaging proof of [the decomposition](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16329). In the rejection term one may retain the sampled orientation as an unobserved auxiliary variable and then forget it. The box replacement uses only the identical current exterior in the component. Its draws and the two class choices agree. The new variables of the label and the pending ones are computed from the component by the local stage and tree transformations; the previous outer coordinates enter via the same rotations. No accumulated approximation is made to the link data used for future decisions.

The dependence on the older indices and their marks uses the local-history rules of Core. Sum the bounded stencil and comparison margins along the levels in physical units. The meshes are geometric, so this costs $C K^6 uL^{-i}$ in total. An arbitrary initial region can be treated by keeping the positions whose neighbourhoods fit, including the margins for whole components that must be reconstructed. Since every estimate for a threshold or an excessively long iteration used just one marginal, the argument also works for two draws conditionally independent given their common observed data.
