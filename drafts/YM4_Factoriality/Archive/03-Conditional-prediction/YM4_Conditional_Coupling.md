# Conditional coupling of Wilson histories at a prescribed sphere

Use [the quotient collar](../04-Wilson-RG/YM4_Quotient_Collar.md) with $r=r(K)$, $w_r=a_r(1+r)^{65}$ and the original periodic selected probability. Let $S$ be the information called $\mathcal S_K$ there, namely the quotient links of the two spatial sides up to time distance $2w_r$ and outside spatial distance $3w_r$ of the sphere. The spatial period is kept in full. Work at each fixed sufficiently large period, taking the cutoff limit first. Let
$$
               f=f_K=\mathbb E_\nu[F\mid X_0]
$$
for a bounded gauge-invariant compact upper reading $F$ of fixed positive clearance. We subsequently take the second-norm closure, including arbitrary fixed physical vectors. No differentiation of $f$ is required.

Draw two full quotient fields independently given $S$. We couple the lifts and forward randomness below. Write $f'$ for the second value. Although the additional randomness is coupled, [the common quotient representative (1)](../06-Spatial-reconstruction/YM4_Centre_Exchange.md) implies
$$
             \mathbb E|f-f'|^2
                  = 2\mathbb E\operatorname{Var}(f\mid S)+o(1). \tag{1}
$$
Indeed for $q=\mathbb E[f\mid \pi U]$ we have $\|f-q\|_2=o(1)$, because conditioning on all quotient links can only improve the approximation from the thin band. The two values of $q$ are conditionally independent given $S$. The two errors are estimated separately by their unchanged marginals. Here and below $o(1)$ means in the original ordered limits.

## The transition and its errors

Retain a time band at each reached level $j\ge r$. Its temporal half-width at $r$ is $w_r/4$, rounded outward to full layers. In going from $j$ to the next finer index $j^+$ add a margin
$$
                    d_j=a_j(1+j)^{62},
$$
again rounding out. The sum of these margins and rounding costs is $o(w_r)$ since the spacings decrease geometrically. The finest band is inside $|t|<w_r/2$ for large $r$. Call the restricted fields $A_j$, including all the temporal links internal to their bands.

Use exactly the selected microscopic marginal at the finest level. At every forward step complete the current band by independent Haar links, use the original blocking rule and keep the next output band. This is a Markov chain. Its transitions are gauge equivariant and each step includes the independent last chord noises conditional on its drift centres. For a given input let $P_j(x,\cdot)$ be the complete transition from $x=A_{j^+}$ to $A_j$, with the completion, the selections and the noise integrated. Use the actual finite-cutoff kernels, before quantisation.

The retained trajectory can be coupled to the restriction of the full forward trajectory with probability of **any** discrepancy tending to zero. As long as they agree in the previous band use the common block choices and the common part of the chord densities in [IV, the local completion comparison](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1553). All finite decision paths for the retained output fit within the previous band. At each output the drift difference costs at most $C e^{-c d_j/a_j}$ after allowing a fixed fraction for the decision paths. The last noise costs at most $C(1+j)$ times this. Sum over $O_{\rm period}(a_j^{-4})$ links and over the first step with any disagreement. The resulting bound tends to zero already at fixed period. The pointwise comparison permits the selected input. In particular the bounded table $d_r$ of [the whole-row estimate (4)](../04-Wilson-RG/YM4_Quotient_Collar.md#a-common-coarse-observation-of-the-whole-row) can be applied to $A_r$ since it uses only its interior. Thus, with $m_j(A_j)=\mathbb E[f\mid A_j]$ for this chain,
$$
                  \epsilon_r=\mathbb E|f-m_r(A_r)|^2=o(1).       \tag{2}
$$
Here $m_K(A_K)=f$. For a fixed general physical vector take row representatives by norm approximation with the bounded inputs above. The conditional projections are contractions, so (2) extends with no approximation rate and with the same choices of indices.

## Coupling at every reached scale

At each step, after seeing both finer histories, choose any coupling with marginals $P_j(A_{j^+},\cdot)$ and $P_j(A'_{j^+},\cdot)$. One particularly useful choice couples the two images on gauge orbits by their common part, then draws representatives by disintegration. The orbit spaces of the finite compact group actions are standard Borel. Equivalently start with the two kernel densities averaged over the site gauges on the output and couple these averaged densities by their common part. The conditional draws back to representatives use the original, unaveraged transition in each marginal. The conditional probability of identical orbits under this maximal coupling is
$$
        \alpha_j(x,x')=\int\min(d\overline P_j(x),d\overline P_j(x')),
                                                                    \tag{3}
$$
where the bars mean pushforward to gauge orbits. No uniform density lower bound is used. If the orbit inputs already agree, equivariance gives $\alpha_j=1$. The posterior $m_j$ is invariant on the orbits by the selected gauge symmetry of the initial law and the transitions. One can use invariant versions throughout.

For **every** adapted coupling of these transitions, including ones chosen to make the drift centres close, put $B=\sum_{j\ge r,\ j<K}\alpha_j(A_{j^+},A'_{j^+})$ on the reached levels. Then
$$
      \boxed{\displaystyle
           \mathbb E\big[\min(1,B)\,|f-f'|^2\big]\le 66\epsilon_r .}     \tag{4}
$$
In particular agreement need not be forced at a predetermined level. The overlap in this bound is that available at the two current states, whether or not it is used for the next draw.

For the proof let
$$
        b_j(x)=\int|m_j(v)-m_{j^+}(x)|^2 P_j(x,dv).
$$
For any $x,x'$ integrate the squared triangle inequality through the common subprobability on orbits. This gives
$$
     \alpha_j(x,x')|m_{j^+}(x)-m_{j^+}(x')|^2
                         \le 2b_j(x)+2b_j(x').
$$
In either marginal the posteriors form a martingale for the increasing fields $\sigma(A_r,\ldots,A_j)$, since the forward Markov chain runs towards $r$. Thus $\sum_j\mathbb E b_j(A_{j^+})=\epsilon_r$. Also
$$
       \mathbb E\max_{i\ge r}|f-m_i(A_i)|^2\le 9\epsilon_r
$$
by applying the second-norm martingale maximal inequality to $m_i-m_r$ and using Minkowski with $f-m_r$, giving $(2+1)\sqrt{\epsilon_r}$ before squaring. For a pathwise comparison put $w_j=\alpha_j/\max(1,B)$, with $\sum w_j=\min(1,B)$. Bound $|f-f'|^2$ by three times the sum of the two squared maximal errors and the squared posterior difference at $j^+$. Multiply by $w_j$, sum and take expectations. This gives $3(9+9+4)=66$. All estimates concern finite histories before taking the limits.

## Restricting the comparison to a neighbourhood of the sphere

Here is an adapted coupling for which an overlap lower bound only sees the two sets of drift centres in the shrinking spatial region.

First couple the initial lifts while keeping the two actual quotient draws. Use the [simultaneous plaquette sampling (3)](../04-Wilson-RG/YM4_Quotient_Collar.md#simultaneous-sampling-of-plaquette-lift-labels) in the two configurations with common uniform variables. Couple the resulting labels to the true labels conditional on each quotient by total variation, integrating the conditional errors with their own marginals. With probability $1-o(1)$ the two true plaquette labels coincide everywhere in the finest band at spatial distance greater than $4w_r$ from the sphere, since the dependence radius is a fixed number of microscopic steps. Here the plaquette labels are relative to the same fixed section. On this set the quotient links already coincide. Thus the relative one-cochain is flat on the two separated regions.

One may make the full group links identical there, up to another fixed rounding allowance, **without changing either marginal**. Use a cubical ball and the complement of a slightly larger cubical ball as in [the two-sided geometry](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#two-independent-lift-sums-at-a-prescribed-sphere), taking full temporal intervals. The inside is contractible. The outside now extends to the spatial period. It has first homology generated by the three period cycles: the portion from the inner boundary to an enclosing cube retracts onto the cubical sphere, and filling the removed ball does not change first homology, by the union along that sphere. Hence any flat difference on the union extends to a global flat spatial twist with a site gauge. Choose the periods first, then extend the site gauges separately from the disjoint pieces. For fixed quotient data and the sampled plaquette labels the conditional law of lifts on the band is invariant under every such change because each extends to the full lattice, leaves the labels fixed and preserves the physical selectors. To justify alignment, first draw any extensions from the two conditional laws. Multiply the second by a flat adjustment to enforce agreement on the specified union, then multiply **both** by a common independent uniform global central flat cochain. Each marginal on each orbit is now uniform, and the adjustment stayed within that orbit. This also works if the conditional laws have more than one orbit. Use the identity adjustment on the exceptional event. Thus the two finest inputs agree outside distance $5w_r$ except with vanishing probability. This step concerns the original Wilson law and the full spatial period, not a product construction for the two sides.

At each forward step use common Haar completions and the same discrete selection variables in the two histories. Increase the possibly different spatial region by $d_j$ and a fixed number of coarse lattice steps. Couple the outgoing noises on the exterior links by the common parts separately. The same local-completion estimate as before bounds the probability of any new exterior discrepancy by $o(1)$ summed over all levels. This estimate is uniform in the agreed inputs. The possible disagreement remains within $6w_r$. Inside it one can use the maximal joint coupling of the product chord noises, independently of the exterior coupling given the centres. If the entire bands coalesce, keep them together thereafter.

Write $Y,Y'$ for the two arrays of pre-noise centres at the current step under these common preparations. Let
$$
     \delta_j^2(Y,Y')=\min_{\gamma}
         \sum_{e\ {\rm inside}}\|Y_e-(\gamma Y')_e\|^2 ,           \tag{5}
$$
where $\gamma$ is a site gauge equal to the identity on every vertex incident to an exterior link. The minimum exists by compactness. On histories agreeing on the preceding exterior,
$$
    \alpha_j(x,x')\ \ge\
       \tfrac12(1-\eta_j)\,
       \mathbb E_{\rm prep}\exp[-C X_j \delta_j^2(Y,Y')] ,             \tag{6}
$$
where $X_j$ is the incoming strength of this step and $\sum_{j\ge r}\eta_j=o(1)$ at fixed period. The prep expectation only averages the new common preparations given the paired inputs. In particular the cost in (6) does not include any interpolation through unlikely configurations.

To see this, for one link the relative entropy of the chord law at $Y_e$ against that at $Z_e$ is at most $C X_j\|Y_e-Z_e\|^2$. In geodesic coordinates vary the second centre. At coincidence the first derivative vanishes by normalisation and the second derivative is bounded by $C X_j$ from the squared chord. Use compactness to compare geodesic and chord distance. Entropies add for the independent link laws inside the region. The affinity $\int\sqrt{dP\,dQ}$ is at least $\exp(-D(P\Vert Q)/2)$ by Jensen, and the common mass is at least half the squared affinity by Cauchy–Schwarz applied to the smaller and larger densities. Rotating the second output by $\gamma$ does not change its orbit. For the outside links the product common mass is at least $1-\eta_j$ by the first-disagreement bound. Multiply the two common masses, push to orbits and average the coupling over the common preparations. This proves (6), also by taking a countable dense set of rotations if needed for measurability.

Equations (2) and (4) imply that the contribution to (1) from every event $B\ge\delta>0$ vanishes. For bounded inputs the same is true on the exceptional exterior discrepancies above by their vanishing probabilities. For fixed physical columns use bounded approximation, or uniform integrability of the squared representatives. The remaining possibility is that histories carrying an appreciable difference have **vanishing accumulated overlap**, even after sharing everything on the exterior. Nothing in (6) makes its right-hand side uniformly positive on that part of the actual conditional law.
