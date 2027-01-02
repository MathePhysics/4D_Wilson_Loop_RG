# Squared prediction across a separating boundary in the presence of the spatial row

Use the unselected Wilson sequence at fixed physical period and the hypotheses of [the conditional comparison](YM4_Conditional_Decay.md), including its spatial reconstruction allowance. The same conclusions hold under the fixed bounded positive selector weights there, at their stated distances. The hinge in the estimate is a variance contraction relative to what can be learned on the enclosing boundary, even when there are earlier observations. The idea of comparing a channel to retaining its input at random occurs in [Polyanskiy and Wu](https://arxiv.org/abs/1806.04195). We give the argument for squared prediction in the Wilson law, including the exceptional part of the measure.

## Packets approaching the row

Use lengths $d$ at index $j$, $b=j^\delta$ with $\delta>0$ sufficiently small. Let $S$ be the two spatial sides on the zero row, with the option of the other side observations in the cited comparison. Let $0<\rho<1$ and $P\ge0$ be fixed. Allow $A$ to contain **all** the original links in
$$
                 |x-x_*|_\infty\le C d,\qquad
                         c b^{-P}d\le t\le C d .
$$
Either sign of the time axis is possible. We show that one may take $D_{\rm obs}$ to include $S$, all the exterior beyond radius $c_1 b d$ about $(x_*,0)$ and all raw links up to a height $h=d b^{-Q_0}$ in either time direction, with a fixed sufficiently large $Q_0=Q_0(P)$. The original observation window must fit within this height. In particular take the cutoff first at fixed $d$. Use the same conditions on the spatial bridge as in the cited comparison with the fixed extra logarithmic margins below. For the two measures
$$
      \mu=\mathcal L(A,D_{\rm obs}),\qquad
      \mu_0=\mathcal L(D_{\rm obs})\,\mathcal L(A\mid S)
$$
the estimate is, for $0\le H\le1$ and every fixed $q$,
$$
            |(\mu-\mu_0)H|
               \le C b^{-2+\rho}\mu_0 H+C_q j^{-q}.               \tag{1}
$$
The exponent $\delta$ can depend on $P,\rho$, but does not depend on $q$.

### Two representations of the same current

We detail the extension of the deterministic estimate since using an unrestricted filling far from the packet would lose powers of the aspect ratio. Use finer reached units $a$ with $D=d/a\asymp b^Q$ where $Q$ is sufficiently large after $P$. Put $D'=b^{-P}D$ and $N\asymp bD$ with room for the exterior. Enclose the graph needed for conditional localisation in a rectangle of diameter $C D$, with distance at least $c'D'$ from the trace. Use the orthonormal currents $\ell_\alpha$ for the [zero-trace norm (5)](../04-Wilson-RG/YM4_Packet_Suppression.md#deterministic-response-for-an-entire-packet) on this graph. A star on a pointwise norm below includes the square sum over the list. A statement about unit combinations of the list can be used for a pointwise bound by duality, component by component.

For every unit combination $\ell$ there are linear choices
$$
 \begin{array}{lll}
     \ell=d_4^*p_1, & \|p_1\|_2\le C b^P,
                    &\operatorname{dist}(\operatorname{supp}p_1,\{t=0\})
                                                             \ge c''D',\\
     \ell=d_4^*p_2+\delta_0 J_2, & \|p_2\|_2+\|J_2\|_2\le C,
                    & d_x^*J_2=0 .
 \end{array}                                                     \tag{2}
$$
Both supports are in a fixed enlargement of diameter $C'D$. The first line follows by the free rectangular curl inverse in (6) there with cutoff gradient $C/D'$ instead of $C/D$. The inverse costs at most $C D$ on the rectangle.

For the second line take a larger box meeting the plane with all three spatial sides and both time ends a distance comparable to $D$ beyond the target. For a one-form with spatial trace zero on this box, remove the time links by a site gradient with primitive zero on that plane. The remaining links are sums of the mixed curls from the plane. Hence the second norm after this adjustment is at most $C D$ times the curl norm. Apply an ordinary cutoff with differences bounded by $C/D$ and extend by zero. This gives a global competitor with zero spatial trace at cost $C$ in curl norm, preserving the current pairing. By the defining dual bound on $\ell$, its restriction to these test functions has norm at most $C$ on the image of the box curl. Represent it by the minimum second-norm plaquette vector on that image. The difference $\ell-d_4^*p_2$ annihilates every one-form vanishing on the spatial trace, hence has the stated support and is a closed current there. Also $\|\ell\|_2\le C$ by testing on its own links with the upper curl bound and zero spatial trace. This proves (2). The second line uses the plane inside the box, without a cutoff at distance $D'$.

In the trace solution (5) of the packet proof use $p_2$ for the far estimates. The trace current is
$$
          J=J_2+K_0^{-1}P_x\tau_0 G d_4^*p_2 .
$$
Thus $J_2$ cancels from $u'=G(\ell-\delta_0 J)$ and from its gradient adjustment, including the primitive of its spatial trace. The estimates of [(4) of the conditional comparison](YM4_Conditional_Decay.md#extension-including-the-full-spatial-current) give for $r=|x-x_*|+|t|\ge C''D$
$$
        |u'|_*\le C D^2 r^{-3},\qquad
        |\nabla u'|_*\le C D^2 r^{-4}.
$$
Indeed for the direct term use the full derivative kernels at separation comparable with $r$. For the plane return the dyadic spatial symbol bound there has decay in the **sum** of the absolute source and observation time distances. For large spatial separation the derivative estimates before summation need no lower bound on the source lag, and for large time separation the observation lag suffices. The $D^2$ is the square root of the count of possible source plaquettes. The same argument applies to the gradient correction. For the two-form primitive of $J$ use the sum of the usual Fourier primitive for the second term and a compact primitive of $J_2$ in the spatial box. The latter exists with norm at most $C D\|J_2\|$ by the free-box curl inverse and duality. Thus outside the box the primitive has bound $C D^2 r^{-3}$ and first difference bound $C D^2 r^{-4}$.

Near the plane use $p_1$ instead. In (7) of the packet proof the spatial derivative kernels at the trace now have bounds at distance $D'+|x-x_*|$ only when the source projection is near $x_*$. On the whole region $|x-x_*|\le C''D$ use just $D'$ as lower distance. This gives $C b^P D^2/(D')^4$ pointwise for $J$ and for $d_4u'$ in the first $c''D'/2$ layers, by the same temporal symbol bounds and the direct kernel. Summing squares on each spatial layer and using the far estimate outside this region costs at most $C b^{10P}/D$. For the cutoff of the plane primitive, only the current itself enters near the box, so the use of a different primitive in the far estimate costs nothing here.

Take $Q_0>10P+8$ and $Q$ sufficiently large that $h/a$ dominates a small power of $D$. Cut off the velocities at the plane and outside as in (3) of that conditional comparison. The squared residual in the dual curl norm is at most
$$
                    C\big\{ b^{-4}+ b^{10P} h/d\big\}.
$$
For the first term use the far estimates with $N\asymp bD$, including the Bianchi bound for the discarded tail of the plane primitive. For the second use time gauge on the first $O(h/a)$ layers and telescope the mixed curl from trace zero before tapering. The retained current $J^*$ has squared array norm at most $C b^{10P}/D$. All the retained primitive first norms and path counts are polynomial in $D$ at fixed $P,Q$. The changes are off the chosen packet and preserve the required cycle velocities.

### Return to the joint law

Use (5)–(7) of the conditional comparison with these currents. In (5) the term linear in the spatial link discrepancies now costs
$$
             C_p D^{1/20} j^{\delta_1/10} b^{5P} D^{-1/2}.
$$
Choose $Q$ large enough to make this less than $b^{-3}$ for a sufficiently small bridge exponent $\delta_1$ relative to $\delta$. All remaining small-patch Taylor errors, including those for the common rotation, have fixed polynomial counts in $b$ times a negative power of $j$ and logarithmic factors. The comparison box, the lifted velocity corrections and the polynomial bounds on the inverse matrix in the cycle variations have only fixed increased polynomial counts. Choose $\delta$ sufficiently small after $P,Q_0,Q$. The arbitrary-depth conditional localisation applies with a polynomial buffer smaller than both $D'$ and $h/a$, also for exterior arguments in one group. The rotation matching the spatial currents uses the unvaried row and the actual side estimator only. Consequently the normalised divergence in (6) there has the same $C_p b^{-2}$ error for every fixed $p$, and the directional bound (7) there follows from that identity with a unit direction. The three-copy integration and fixed-moment truncations give (1). This proof does not require a uniform moment bound on the maximum of all the scalar scores on the physical volume. The exceptional estimate in (1) is an absolute error for a prescribed packet.

## Comparison with seeing the enclosing boundary at random

Use the exact microscopic surface $Z$ around $A$ obtained from the box with spatial half-width and top time $2c_1 b d$, bottom time at $h/2$, taking $c_1$ small fixed and making the spacings compatible. Keep its tangential links. All of $Z$ is among $D_{\rm obs}$. Write $T$ for **any** subobservation of $D_{\rm obs}$ containing $S$, using only exterior data of this box, with its walls permitted. Let $f$ be any bounded function of its exterior among the same data, for instance on the original row with or without the opening. For brevity put
$$
   V(T)=\|P_T f\|_2^2,\qquad
   \Delta(A\mid T)=V(T,A)-V(T).
$$
Then
$$
          \boxed{\displaystyle
          \Delta(A\mid T)\le C b^{-4+2\rho}\Delta(Z\mid T)
                                     +C_q j^{-q}\|f\|_\infty^2.}   \tag{3}
$$
Use subobservations of this specified exterior, rather than arbitrary subobservations in the part of the thin band above the bottom of the box. This makes the microscopic Markov comparison exact. The box can be adjusted within the spare margins of (1).

In fact let $u=P_{T,Z} f-P_T f$, $v=P_{T,A}f-P_T f$. By the plaquette Markov property $\mathbb E_\mu[\bar u v]=\|v\|_2^2$. This holds also when the exterior includes the positive selectors. Under $\mu_0$ the same pairing is zero, since $T$ contains $S$ and $\mathbb E[u\mid T]=0$. Denote the two coefficients in (1) by $\lambda,\eta$, with $\lambda<1/2$. The absolute variation measure of the difference of the two laws is bounded above by $\lambda\mu_0$ plus a positive measure of mass at most $2\eta$, by applying (1) on the two Hahn sets. Therefore with $M=\|f\|_\infty$
$$
       \|v\|_2^2\le\lambda \|u\|_2\|v\|_{2,\mu_0}+8M^2\eta,
       \qquad
       (1-\lambda)\|v\|_{2,\mu_0}^2\le \|v\|_2^2+4M^2\eta .
$$
The law of $u$ is unchanged. Substitution and Young's inequality prove (3). This gives the further factor $\Delta(Z\mid T)$ compared with the bound by the supremum alone. No smoothness or number of observed outcomes enters it.

Let $A_i$ be a finite collection for which the enclosing boxes are disjoint, and every other box lies in the allowed far region for each comparison. Keep the base $T$ outside the boxes and admissible in each comparison. If $J$ retains $i$ independently with probability $p_i=C b_i^{-4+2\rho}$, then
$$
            V(T,(A_i)_i)
                \le \mathbb E_J V(T,(Z_i)_{i\in J})
                            + M^2\sum_i C_q j_i^{-q}.             \tag{4}
$$
Indeed for one index rewrite (3) as the convex combination with weights $1-p_i,p_i$, putting all other remaining observations and already chosen boundary values into its prior information. Repeat for each choice of earlier retained indices. This is a comparison of squared predictions. No coins in the right experiment are inferred from the fields. The same proof works with additional observations after conditioning on the choices, provided all inclusions and distances in that application of (3) hold.

### Nested uses

Fix an integer $n$. Start with packets of radius $d$ at height comparable to $d$. The observations of one packet can be replaced successively by the surrounding boundaries of $n$ nested boxes, with the original row held. More precisely use successive sizes $d_{r+1}=C_* b d_r$ with $C_*$ large enough for the previous entire boundary, $P_1=0$ and, for example, $P_{r+1}=10P_r+14$, taking $Q_{0,r}=10P_r+9$. The bottom of the preceding boundary then has height at least $c d_{r+1} b^{-P_{r+1}}$ and the new bottom lies below it. All these scale indices differ by $O_n(\log j)$, so use one common $b=j^\delta$ with $\delta$ sufficiently small for this finite list. The constant multiples in (1) accommodate that rounding. Use the microscopic limit first for the needed bridge margins. Suppose the base $T$ and the bounded $f$ are in the common allowed exterior, for example use $T=S$ and a bounded variable of the raw zero row. Then
$$
     \Delta(A_1\mid T)
          \le (C_n b^{-4+2\rho})^n\,\Delta(Z_n\mid T)
                                       +C_{q,n}M^2 j^{-q}.        \tag{5}
$$
Apply (3) using the preceding boundary as the packet. One can also apply (4) through these steps to separated centres with sufficient space at the final size. For $\rho<1/2$ the factor per enlargement is smaller than the inverse spatial volume ratio. The constants and admissible $\delta$ here are for **fixed** $n$. The absolute remainder cannot simply be summed over exponentially many positions. In particular one cannot use (4) on touching boxes by putting their common neighbourhood in the prior and citing (1).
