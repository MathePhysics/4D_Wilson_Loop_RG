# A power bound after fixing the spherical sides, with exterior measurements

Use the original microscopic data $\mathcal R$ in $|t|\le 2w$ and the quotient sides $S$ of the [packet calculation](../04-Wilson-RG/YM4_Packet_All_Depths.md), in the spatial bridge range. The statement also holds for the quotient spatial sides $S_0$ alone. Write $d$ for a physical length going to zero, $i_*$ for its mesh index, so $d\asymp a_{i_*}$. Assume the index $k$ in the spatial bridge is at least $i_*+C_*\log k$ for a sufficiently large fixed multiple, including the limit with cutoff taken first at fixed $d$. Take a whole box $A$ of **raw** links of side $C d$ at time distances between $c d$ and $C' d$ on one side of the row. For any $0<\rho<1$ there exists $\delta>0$ such that for
$$
                 b=i_*^\delta
$$
one can take as $B$ any microscopic observations exterior to the cube of radius $b d$ about the projection of this box on the row. Use the unselected law at fixed compatible period, or fixed bounded positive selectors at positive clearance, including their arguments among the exterior data. With $D=(\mathcal R,B)$ the following holds for all $0\le H\le1$ and every $q$:
$$
 \left|\mathbb E H(A,D)-
      \int H(a,D)\,\mathcal L(da\mid S)\,d\mathbb P\right|
 \le C b^{-2+\rho}\int H(a,D)\,\mathcal L(da\mid S)\,d\mathbb P
                              +C_q i_*^{-q}.                        \tag{1}
$$
In particular this controls the **conditional** distribution even when a measurement includes both the full row and all exterior links. For a bounded $F$ of $A$, any fixed $p<\infty$, and any pair of subobservations $S\subset T\subset T'\subset D$, it gives
$$
      \|P_{T'}F-P_T F\|_p
                           \le C_p b^{-2+\rho}\|F\|_\infty .       \tag{2}
$$
Indeed the signed discrepancy in (1) has variation density bounded by $C b^{-2+\rho}$ times the second measure except for a remainder of arbitrarily small polynomial mass, by the two Hahn decompositions. Disintegrate with their common $D$ marginal, use the bound two for variation of probabilities, then use conditional contraction. One may also use any function of the box and $T$ with bound one. For a tilt that is a function of $B$ the comparison can be proved directly with its weight, or by comparing first with the unselected kernel and then disintegrating the selected law over $S$ again.

This replaces the previous logarithmic estimate in this range. The powers in the exponent of $b$ are independent of the number of microscopic links in $A$, even as $K\to\infty$ at fixed $d$.

## Extension including the full spatial current

Choose a finer reached mesh $a=a_i$ with $D_0=d/a\asymp b^{20}$, using bounded rounding of the ratio. Use $N\asymp b D_0$ a sufficiently small fixed fraction of the distance to $B$ in these units, and $h_0=\lfloor D_0^{1/5}\rfloor$. All powers of $b$ below are chosen before making $\delta$ small. Let $Q,G$, the cycle currents $\ell_\alpha$, their lifts $u'_\alpha$, spatial currents $J_\alpha$, primitives $B_{J,\alpha}$ and the array norm $|\cdot|_*$ be as in [the deterministic response (5)–(7)](../04-Wilson-RG/YM4_Packet_Suppression.md#deterministic-response-for-an-entire-packet), now on a fixed enlargement of the reached box with positive time clearance. In particular the currents are normalised by the inverse of the form at **zero spatial trace**. Use the **entire** end row for the current. We prove the following improvement of the outer cutoff bound with no logarithmic loss at the sphere:
$$
 \begin{split}
      (\ell_\alpha,v_\gamma)&=\delta_{\alpha\gamma},\\
      \sum_\alpha\|Q v_\alpha-\ell_\alpha+\delta_0 J^*_\alpha\|_{-1}^2
             &\le C\{(D_0/N)^4+h_0/D_0\},                         \tag{3}\\
      J^*&=d_x^*(\lambda_N B_J),\qquad
                        \sum_\alpha\|J_\alpha^*\|^2\le C/D_0 .
 \end{split}
$$
Here $\|\cdot\|_{-1}$ is dual to the counting norm of the four-dimensional curl, $\lambda_N$ cuts off at distance comparable with $N$, and the velocities vanish through time distance $2h_0$ and outside the cube of radius $2N$. Use separate notation $\delta_0$ for injection of the spatial current at zero time. There is no removal of the primitive near the aperture.

We detail the sharper spatial cutoff for the velocities. With the centre of the box projected to the origin, for $r=|x|+|t|\ge C D_0$,
$$
               |u'(x,t)|_*\le C D_0^2 r^{-3},\qquad
        |\nabla u'(x,t)|_*\le C D_0^2 r^{-4}.                       \tag{4}
$$
For $G\ell$ this is the compact filling with norm bounded uniformly on unit combinations of the normalised currents, and the kernel of $G d_1^*$ with its first differences. For $G\delta_0 J$ use the partial temporal transform in the proof of (7) there. At spatial momentum of magnitude $p$ it maps one plaquette in the source filling to the link, with symbol of order zero and bounds for spatial derivatives of order $n$ by $C_{n,M}p^{-n}(1+p(D_0+|t|))^{-M}$ after moving the phase of the plaquette centre out. Indeed $J$ has order one and decay in the source time distance, and the partial transform of $G$ has order minus one with decay in $|t|$. A time difference of $G$ has order zero including at lag zero by the same odd-leading-term subtraction. Hence one difference gains a power of $p$. Dyadic summation in three dimensions and the second norm over the $O(D_0^4)$ possible source plaquettes give (4). The starting estimates for the whole array use operator norm at one output component, which is exactly its sum-of-squares norm over an orthonormal family.

The gradient correction needs the same decay before the outer cutoff. Solve $\tau_0 u'=d_x\phi_0$ as in the packet calculation and extend $\phi_0$ with multiplier $\exp(-|t|\sqrt{\widehat\Delta_x})$. The spatial symbol from a source plaquette is of order minus one with the same type of decay. Thus the first differences of this extension obey the size bound in (4), and first spatial differences of those obey the second bound. A time difference at the cusp uses the order-zero bound for a first difference only. Subtract its gradient. In $|t|\le 6h_0$ use a further scalar primitive with zero initial value and temporal difference equal to the remaining temporal link. Extend it with a cutoff to zero through the next $6h_0$ layers, with first differences of the cutoff bounded by $C/h_0$. In that region at spatial distances $\gtrsim N$ its time difference costs at most $C D_0^2 r^{-3}$, and its spatial differences at most $C h_0 D_0^2 r^{-4}$. Thus the new representative has the size bound in (4) on the outer annulus. Its curl has not changed.

In the first $6h_0$ layers the temporal links of the lift are zero and the spatial ones are sums of its mixed curls from zero spatial trace. Taper to zero through $2h_0$, and to the original value by $4h_0$. The squared change of curl is $\le C h_0/D_0$ summed over the list, by the per-layer estimate preceding (9) of the packet calculation and Cauchy–Schwarz on the partial sums. On the outer annulus the size bound is preserved. Cutting off there costs squared curl at most $C D_0^4/N^4$ by (4), summing the curl tail and the first cutoff differences. These changes retain the requested cycle velocities. Finally the discarded tail of the spatial primitive costs the same dual squared norm by [the discrete Bianchi bound (9)](../04-Wilson-RG/YM4_Packet_Suppression.md#the-response-away-from-the-observed-band) with linear time taper through $N$ layers and the pointwise bounds (7) there. The derivative of the retained primitive has squared norm at most $C/D_0$ by the same spatial summation. This proves (3).

## The common part of the score can be read from the two sides

Apply [the spatial bridge on the whole row](../06-Spatial-reconstruction/YM4_Spatial_Bridge.md) at $a_i$, using independent seeds $\xi$. In the common rooted frame form the scaled plaquette pairing $M$ of $\lambda_N B_J$ with the spatial row of $V_i$. There is an array $M_{\rm obs}$ formed from $(S_0,\xi)$ and a single adjoint rotation $O$ determined by that data and the spatial row of $V_i$, for which for every fixed large even $p$,
$$
                 \| O M-M_{\rm obs}\|_{L^p}
                           \le C_p D_0^{-1/3}.                    \tag{5}
$$
Use the bridge pairing with the *whole* primitive including its entries crossing the sphere. We give the high moment account because it matters for relative comparison. In the proof of the [spatial current estimate](../06-Spatial-reconstruction/YM4_Spatial_Proxy.md#spatial-smeared-currents), on the common chart the linear difference is the sum against $J^*$ of the single-link discrepancies transported back to the common frame. These scaled readings have $p$-norm at most $C_p i^{\delta_1/10}$ for bridge jump exponent $\delta_1$ chosen small after $\delta$. For the estimate of their sum use (1) of [the local sum calculation](../04-Wilson-RG/YM4_RG_Local_Sums.md) with separation $D_0^{1/30}$ and history boxes of side $D_0^{1/1500}$, as allowed in the spatial current estimate. The bound is at most
$$
                C_p D_0^{1/20}i^{\delta_1/10} D_0^{-1/2}
                             + C_p i^{-c}
$$
in norm, using (3) and Minkowski in $L^{p/2}$ for the sum of squares. The exponent $c$ is fixed before decreasing $\delta$; the nonlinear and path errors have fixed polynomial counts in $b$ times a negative power of $i$ by the Taylor argument there. On the common chart one can allow $i^{c'}$ for the scaled link discrepancies with $c'$ fixed small, then choose $\delta$ small. Use arbitrarily high moments of the link estimate for its complement, with polynomial suprema. The same holds for the curvature charts. Choose $\delta_1$ so the displayed estimate implies (5). First compare with the unobserved alignment from the bridge, then minimise over the single compact adjoint group as in [the removal of the frame](../04-Wilson-RG/YM4_Packet_All_Depths.md#elimination-of-the-unobserved-common-rotation). The minimiser leaves all varied links free. The observed array is bounded by a fixed polynomial because the plaquette readings are clipped. There is no need for the two branches of the bridge to have individual pointwise errors below the plaquette noise.

## Relative comparison of the conditional laws

Use the actual joint law of $V_i,D,\xi$. The reverse comparison for a polynomial region in [the packet argument](../04-Wilson-RG/YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid) with [the arbitrary-depth margins](../04-Wilson-RG/YM4_RG_Local_Sums.md#conditional-localisation-of-the-histories) gives the following two facts with errors smaller than every power of $1/i$.

* The conditional law of $A$ for this comparison is represented by a probability kernel on the enlarged reached box, jointly with $D$. Use independent restoration of its site gauges after working with the invariant quotient. Since no measured link of $D$ meets that box there is no cross-group gauge restriction.
* On every varied link the score of the conditional law of $V_i$ given $D$ differs from its ordinary unselected score by a negligible amount in every fixed $L^p$ norm. Indeed use a smaller positive exponent for the polynomial buffer, leaving distance at least $h_0$ to the band and a fixed fraction of $N$ to the far set. Apply (2) of the packet comparison to the outside group together, using the polynomial last-chord bound for the higher moments. This conclusion also follows on index fractions from (1) of [the weighted estimate](../04-Wilson-RG/YM4_Weighted_Reverse.md) with weight one.

Take the normalised cycle readings of the enlarged reached box in these frames, and rotate the whole array by $O$, calling the result $Z$. Use the left velocities of (3) in the corresponding frame with the same adjoint change on colour. The exact derivative correction with the inverse of the actual cycle derivative and the smooth product cutoff of [the packet variation (13)](../04-Wilson-RG/YM4_Packet_Suppression.md#an-exact-variation-of-the-packet-coordinates) gives fields $W_\alpha$ with
$$
  W_\alpha Z_\gamma=\zeta\delta_{\alpha\gamma},\qquad
    -\operatorname{div}_{p(V_i\mid D)} W_\alpha
        =\zeta(Z_\alpha-M_{{\rm obs},\alpha})+E_\alpha,\qquad
                 \|\,|E|\,\|_p\le C_p b^{-2} .                    \tag{6}
$$
In the divergence identity integrate first in the varied variables with the unvaried ones fixed. In particular no derivative of $O$ occurs. All variables and remainders here have polynomial suprema at fixed $i$, and $0\le\zeta\le1$ with $\mathbb P(\zeta\ne1)=O_q(i^{-q})$.

To check the last estimate, the residuals of (3) pair with the scaled logs with total $L^p$ norm at most $C_p(b^{-2}+\sqrt{h_0/D_0})$ plus a fixed polynomial in $b$ times a negative power of $i$. Use the local curl representation and high moment argument following (6) of [the shell calculation](../04-Wilson-RG/YM4_Wilson_Shell_Decay.md#the-unweighted-comparison-and-colour-cancellation) with the larger analysis radius $i^{1/400}$. The number of modes, norms of the velocities and sums of first norms in the local representation are polynomial in $b$ by the compact supports and the estimates above. The ordinary score error, the changes from the actual frames, the derivative correction, the cutoff derivatives on failure and the Haar term have the same spare powers by the proof of (13) of the packet comparison with these radii. The leading term $(Q v,z)$ is the cycle reading minus the full trace pairing up to precisely that residual. Replace the trace by the rooted plaquette expression by Taylor, and then use (5). This proves (6) with $\delta$ small enough independent of $p$. The estimate holds for all large fixed even moments, which is sufficient below.

Take three independent copies conditional on $(S,\xi)$, keeping $D$ for each of the three. Thus all three copies have the same $M_{\rm obs}$. For a unit direction $u$ depending arbitrarily on $(S,\xi)$ and the other two copies, in the remaining copy $r$ one has
$$
              \|u\cdot(Z^{(r)}-M_{\rm obs})\|_p\le C_p .           \tag{7}
$$
Use (6) with that direction, multiplying by the $(p-1)$-st power of the centred reading for even $p$. The leading derivative gives $(p-1)$ times the preceding even moment. On removing $\zeta$ the error is negligible by the polynomial supremum bounds and the single-copy probability. Hölder bounds the other error by the $p$-norm of $E$ times the $(p-1)$-st power of the norm sought. Division gives (7). The conditional disintegration is legitimate since $S$ is a function of $D$ and the seeds are independent of all the original variables. A direction from another copy is fixed in this integration.

Let $L$ be a fixed skew matrix on the three copy indices killing $(1,1,1)$ and with exponential at one the cyclic permutation bringing the second entry to the first. For a smooth nonnegative table $H$ of the first cycle reading and the first $D$, bounded by one, set
$$
        m(t)=\mathbb E\left[(\prod_r\zeta_r)
                     H((e^{tL}Z)^{(1)},D^{(1)})\right].
$$
Here $Z$ denotes the three-copy list. Integrate the derivative by parts as in [the three-copy calculation](../04-Wilson-RG/YM4_Packet_Suppression.md#cycling-three-conditional-copies). The diagonal of $L$ is zero, and the leading score term cancels pointwise since
$$
            \sum_{r,s}L_{rs}
                   (Z^{(r)}-M_{\rm obs})\cdot Z^{(s)}=0 .
$$
Every other multiplier is a bounded constant times
$$
                          E^{(r)}\cdot(Z^{(s)}-M_{\rm obs}),\qquad s\ne r .
$$
This uses the zero row sums. By (7) with the normalised direction of $E^{(r)}$ and by Hölder and (6), each such multiplier has $p$-norm at most $C_p b^{-2}$ for every fixed $p$. Thus it is bounded by $b^{-2+\rho/2}$ except at cost $O_q(i^{-q})$ by choosing the moment after $q$. There are only six ordered pairs. On the complements of the good cutoffs one can use the polynomial bounds. The estimates give
$$
                 |m'(t)|\le C b^{-2+\rho/2} m(t)+C_q i^{-q}.
$$
The integration uses the actual conditional densities at the original coordinates throughout. No estimate of derivatives of $H$ occurs on the right. Integrate in $t$, remove the cutoffs and extend to measurable tables by approximation with respect to the two endpoint laws. Restore the reached graph from the cycles and use the actual reverse kernel on that graph. Averaging the independent $\xi$ is valid because the two endpoint laws of the gauge-invariant reading are independent of this choice: $O$ has only effected a common rotation. At time one the outcome comes from a copy independent of the first $D$ at fixed $S$. This proves (1) and (2).

On the same scale one can therefore order disjoint packets of this size at mutual distances at least $3bd$ and bound the sum of squared prediction gains for a bounded reading of $\mathcal R$ by $C n b^{-4+2\rho}$ for $n$ such packets. Indeed use (1) with all earlier packets as exterior data and then project the signed comparison onto the new packet and earlier outcomes at fixed $S$. The product kernel for the new packet is independent of $\mathcal R$ at these fixed data; restoring its actual marginal costs at most the same relative order and negligible additive error by disintegration. Equivalently, for a unit bounded reading $g(\mathcal R)$, integrate $(g-\mathbb E[g\mid T])$ against a bounded table of $(A,T)$ for $T=(S,\text{earlier packets})$. The conditional product term is zero, and the bound against nonnegative tables relative to that product controls the squared norm after using the sign of the projected difference and truncating at $C b^{-2+\rho}$. Martingale orthogonality then gives the stated sum. This count alone does not cover all measurements on a macroscopic time section.

## Short proof if only the squared prediction gain is wanted

For the $L^2$ gain one can stop at (6) with $p=2$. Take the cutoff to be a square. In (6) the error then satisfies $\mathbb E[|E|^2/\zeta]\le C b^{-4}$ with the zero convention, since only the cutoff derivative needs attention after division and its squared norm divided by the cutoff is bounded by four times that of the unsquared derivative. Work under the probability tilted by $\zeta/\mathbb E\zeta$, which differs by negligible variation. Write $T=(S,\xi)$ or augment it with any of the common observations from $D$, and put $Y=Z-M_{\rm obs}$. Then for the tilted probability
$$
             \mathbb E[\partial_j H(Y,D,\xi)]
                      =\mathbb E[(Y_j+e_j)H(Y,D,\xi)],
                 \qquad \mathbb E|e|^2\le C b^{-4}.
$$
Use (6) and take $e=E/\zeta$ before optional conditional projection. At given $T$ put $q_T=\mathbb E[|e|^2\mid T]$. For $q_T\le1$, apply this identity to a linear function in any unit direction $u$. It gives $\mathbb E[|u\cdot Y|^2\mid T]\le4$ by Cauchy–Schwarz.

Take two independent copies given $T$. For a smooth bounded table $a$ put $Y(t)=Y_1\cos t+Y_2\sin t$ for $0\le t\le\pi/2$. In differentiating the conditional mean of $a(Y(t),D_1,\xi_1)$, integrate by parts with velocity $(Y_2,-Y_1)$ in the original coordinates. The leading term cancels since $Y_1\cdot Y_2-Y_2\cdot Y_1=0$. The remaining multiplier $e_1\cdot Y_2-e_2\cdot Y_1$ has conditional second norm at most $4\sqrt{q_T}$ by independence and the directional estimate. Apply the same calculation to $a^2$. Cauchy–Schwarz then gives
$$
 \left|\frac{d}{dt}\sqrt{\mathbb E[a(Y(t),D_1,\xi_1)^2\mid T]}\right|
                        \le 2\sqrt{q_T}\|a\|_\infty .
$$
Use a positive regularisation at zero. More directly, for a unit bounded reading $g(D_1)$ centred at fixed $T$ use $a(Y,T)g(D_1)$ in the first calculation. Its endpoint mean at $\pi/2$ is zero. By the square-root estimate applied to $a(Y,T)$ its initial absolute mean is bounded by
$$
        C\sqrt{q_T}\big(\|a(Y,T)\|_{2\mid T}+
                                   \sqrt{q_T}\|a\|_\infty\big).
$$
Take $a=\mathbb E[g\mid Y,T]$ by bounded approximation. The left side is $\|a\|_{2\mid T}^2$, giving $\|a\|_{2\mid T}^2\le C q_T$; the large-$q_T$ case is trivial. Average and undo the tilt by the bounded variational formula for the squared prediction norms. The independent reverse kernel of the reached box can only reduce gain and the variation errors are negligible. The same proof handles prediction in the other direction by using the corresponding centred factors at fixed $T$, or by applying the estimate for square roots to partitions. Thus for bounded readings of the row one obtains the squared gain $C b^{-4}$ without the extra power loss or a relative comparison for rare outcomes.
