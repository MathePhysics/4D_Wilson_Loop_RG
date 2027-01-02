# The all-regular event in the reached prediction problem

Use the original arrays and the original conditional law of [the reached risk (7)](../../Working/YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid). The distinction between restricting that probability and normalising a separate small-field ensemble matters here. Write $Y$ for the bounded target difference, $|Y|\le M$, and $F$ for the observed reached links. Take the ordered limits at fixed $i$, $r=i-O(\log i)$, with $a_r$ the reached spacing. Let $G_i$ denote the width parameter of the omitted spatial band, to distinguish it from the gauge group. It is $i^{-4}$ up to bounded ratios in the delayed calculation.

## A bound with the observation already fixed

Choose a single target time row in the missing band and a disjoint collection of spatial plaquettes there, with no link in $F$. For any native cutoff large enough the final chord draws of these links have, conditionally on the preparations, the density
$$
         k_e(v)=Z_\kappa^{-1}
                  \exp(-\kappa\|v-H_e\|^2/2),\qquad \kappa\le C r .
$$
Here $H_e$ is the drift centre and $\kappa=X_{\rm in}/s$. This uses [the normalised kernel](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1965) and [the strength bound (1)](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect). The normaliser is for Haar probability, so $Z_\kappa\le1$. The upper bound on $\kappa$ uses the fixed jump and fixed noise parameter. Condition on the microscopic variables, all preparations through the drift centres, $F$ and every final draw except one distinguished edge per selected plaquette. This preserves the product conditional density on the distinguished edges. It also works with the selected probability, because the selector does not use these final noises.

Use chord threshold $\zeta>0$. Conditional on the fixed links of the plaquette its passing set on the remaining edge is a ball of radius $\zeta$ at some group element $Q$, by bi-invariance and inversion. For every centre $H_e$ there is a ball of radius $\zeta/2$ in the failing set and inside the ball of radius $6\zeta$ at $H_e$, for all sufficiently small fixed $\zeta$. If $\|H_e-Q\|\ge 2\zeta$ use $H_e$. Otherwise use a point at chord distance $3\zeta$ from $Q$, available along a nontrivial one-parameter subgroup. The Haar volume of that ball is at least $c\zeta^{\dim\mathsf G}$ by the regular chart at identity, where $\mathsf G$ is the compact connected gauge group. Thus every one of the distinguished plaquettes has conditional failure probability at least
$$
                 q_r=c\zeta^{\dim\mathsf G} e^{-C_1 r\zeta^2}.
$$
The assertion is independent of the frames and holds for every preparation, including ones far outside the regular charts. For $N$ such plaquettes the failure count stochastically dominates a binomial count with parameters $N,q_r$. In particular if $S$ implies passage on this collection, then
$$
                     \mathbb P(S\mid F)\le e^{-Nq_r}.                 \tag{1}
$$
For at least one failure the conclusion follows just by multiplying the conditional success probabilities. Integrate the auxiliary conditioning last.

There are at least $c_R G_i a_r^{-3}$ edge-disjoint plaquettes in the target row of the spatial band. Indeed a rectangular patch of the sphere admits a graph with bounded derivative and a fixed transverse area. Pack lattice plaquettes at a fixed multiple of their spacing in the middle of the band, using $G_i/a_r\to\infty$. Therefore for any fixed threshold with $C_1\zeta^2<3\log L$ within the chart range,
$$
                   \mathbb P(S\mid F)\le \exp(-\exp(c r)) .         \tag{2}
$$
This bound applies to complete regularity at that threshold in the unobserved band. It does not identify an arbitrary preassigned regularity threshold with this smaller one. For the complete target array one can instead use the allowed enlargement of the spatial box in [the finite observation theorem](../../Working/YM4_Finite_Observation_Times.md). For a fixed threshold whose failing set has positive Haar measure, the global bound $k_e\ge e^{-C_2r}$ gives (2) for passage across the whole enlarged array once $3(P+1)\log L>C_2$, using a box of radius $L^{Pi}$. This second assertion uses that choice of the enclosure.

## Consequence for the variance with its original weights

Set $p_S=\mathbb P(S\mid F)$. Both
$$
 \mathbb E[1_S |Y-P_FY|^2\mid F]\le4M^2p_S,\qquad
 p_S\operatorname{Var}(Y\mid F,S)\le M^2p_S
$$
hold at the cutoff, with the convention of zero weighted variance at $p_S=0$. Moreover
$$
 \operatorname{Var}(Y\mid F)
   =(1-p_S)\operatorname{Var}(Y\mid F,S^c)
    +p_S\operatorname{Var}(Y\mid F,S)
    +p_S(1-p_S)|\mathbb E[Y\mid F,S]-\mathbb E[Y\mid F,S^c]|^2 .
$$
Consequently the last two terms together cost at most $5M^2\exp(-\exp(c r))$ under (2). This is $o(bh)$ on either schedule. The bounds are uniform at the finite cutoffs in question and transfer directly to the integrated risks. The complement includes configurations with sparse, isolated failures in a predominantly regular field. Replacing it by a configuration containing a connected large region of failures is unjustified.

For the separately normalised probability on $S$ this argument gives no decay of the variance. Also, the earlier prediction error bounds in the original probability cannot be used after dividing by $p_S$. In particular this calculation does not give a small-field estimate on the regular portions of a typical configuration with defects.
