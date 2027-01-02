# A packet comparison uniform in the number of earlier grids

The spatial reconstruction removes the restriction that the packet scale in [the packet comparison](YM4_Packet_Suppression.md) be only a polynomial factor above the microscopic side width. We keep the prescribed sphere, $\mathcal R$, $S$, the fixed period and selectors of that calculation. Let $i$ be any sufficiently large reached index, with at least one incoming chord, and $a=a_i$. Put $D=\lfloor i^\rho\rfloor$, $d=aD$, for a sufficiently small fixed $\rho>0$. Require $w\le a$, allowing also fixed multiples by increasing the lower threshold on $i$. Thus we may take the cutoff to infinity first **at each fixed $i$**. A box $\mathcal A$ of microscopic links has size at most $C d$, times in $[c d,C'd]$ and spatial distance at most $C d$ from the prescribed sphere, for fixed positive constants. Then uniformly at these cutoffs
$$
       \mathbb E_\nu\|\mathcal L_\nu(\mathcal A\mid\mathcal R)
                      -\mathcal L_\nu(\mathcal A\mid S)\|_{\rm TV}
                                  \le C (\log i)^{-1/2}+C h_K^2.    \tag{1}
$$
The side estimator used below is a function of a spatial row only, with independent seeds. In particular no coarser time interval was added to $S$.

Use the local comparisons of the packet calculation in the extended range proved in [the history localisation](YM4_RG_Local_Sums.md#conditional-localisation-of-the-histories). At the first comparison choose margins $i^\eta$ with $0<\eta<\rho/4$. This gives the packet kernel on the reached box and (2) there with $i$ in place of $K$. All variation errors are smaller than any power of $1/i$. The proof does not sum over the outside data. Include the distant selectors on that side as there. For the actual moments and cycle variations use analysis radius $i^{1/400}$ and $X_i\ge c i^{1/4}$ as in [the local integration identity](YM4_RG_Local_Sums.md#the-actual-local-integration-identity). The cutoff at $i^{-1/16}$ and the good threshold $P_i/\sqrt{X_i}$ suffice; here $P_i$ is a logarithmic power. All powers of $D$ arising in a fixed number of differentiations are absorbed by taking $\rho$ sufficiently small. In particular the moment error in (3) of the packet calculation can be taken as $C i^{-1/2000}\|q\|_1^2$.

In the construction of the boundary currents in (8) of that calculation use $m_*=\lfloor D^{1/3}\rfloor$ in the spatial and time logarithmic cutoff. It is well above $w/a$, and $\log(D/m_*)\ge c\log i$. Keep the time exclusion of the variation fields as in that proof. Write $M^-,M^+$ for the two unaligned bank readings of the primitive, now in the frames of the two local roots on the true reached field. Denote by $P$ the single connector on the reached field from the first root to the second. The true reading in common frames is $M^-+\operatorname{Ad}_P M^+$. We explain why it can be computed up to rotation and vanishing second norm from the spatial observations.

## Comparing the two roots

Let $W_i$ be the [spatial reconstruction](../06-Spatial-reconstruction/YM4_Spatial_Proxy.md), with exponents $\delta$ there chosen sufficiently small compared with $\rho$. Obtain its links by the independent initial site randomisation as in that proof. All needed reconstruction stencils are in the two raw inner portions $L_0$ of the microscopic sides, since they stay at distance at least $c m_* a$ from the sphere and have radius $C a$ on the row. Write $U_-,U_+$ for the adjoints of its two comparison gauges at the bank roots. These are unobserved in the estimation. With $\widetilde M^\pm$ the readings on $W_i$, [the spatial current estimate](../06-Spatial-reconstruction/YM4_Spatial_Proxy.md#spatial-smeared-currents) gives
$$
            \mathbb E_\nu\sum_\pm |M^\pm-U_\pm\widetilde M^\pm|^2
                                                        \le C i^{-c_1}.   \tag{2}
$$
Norms include all currents and colours. Use paths in the banks joining the plaquettes and roots with fixed polynomial lengths in $D$. The constants include the fixed change to the selected law.

We need a matrix estimating $U_-^{-1}\operatorname{Ad}_P U_+$. At the scale $m_*$ use **smeared** spatial plaquettes. In a signed coordinate chart take $N_*=\lfloor D^{1/4}\rfloor$ pairs of boxes at height offsets $\pm C_1m_*$ from the graph, with their two tangential parameters equal within each pair, stepped by $C_2m_*$ along a parameter axis across the pairs. Use rounded heights with the same separation in each pair. The constants ensure all the boxes and their needed enlargements fit the banks, with paths as in the packet calculation. Put $s=m_*$. At each centre $x$ take the weighted sum of the scaled rooted spatial plaquette logs in the two parameter directions with coefficients
$$
                       s^{-1}\chi((z-x)/s),
$$
where $\chi$ is a nonzero smooth nonnegative compact bump of sufficiently small fixed support. Let $H_j^\pm$ be these readings on the reached field, in the respective bank frames. Their analogues on the spatial reconstruction are $\widetilde H_j^\pm$.

The squared first spatial difference norm of each coefficient array is $O(1/s)$. Thus (2) holds for each such reading, uniformly in $j$, by the proof of the spatial current estimate. For the true readings we need fourth moments and the mixed contraction. The squared dual curl norm of each reading's linear part is bounded by a constant: apply the time extension (9) of the packet estimate to the coefficient array tapered linearly to zero through time $s$. The two terms cost $O(s/s)$ and $O(s/s)$ from the coefficient and its derivative. Hence the second moments are bounded. Fourth moments are bounded as well: the four-entry integration identity in [the bank-frame estimate](YM4_Packet_Suppression.md#the-side-reading-in-a-common-colour-frame) applies with the smaller $i$ exponent just noted. The absolute sums of all coefficients are bounded by $C s^2$, so for small $\rho$ the fourth moment errors remain $O(i^{-c_2})$. In that calculation the log components from the second bank are first transported to the first root by $P$.

The leading cross coefficient $\tau_s$ of a matched pair is bounded below by a fixed positive constant. Indeed between any two points of the two bump supports the separation has a component $2 C_1 s+O(s\,{\rm diam}(\operatorname{supp}\chi)+1)$ along the transverse axis, with the two spatial parameter components small relative to it. The degree-zero symbol calculation of (11) of the packet proof gives the kernel
$$
    -\frac{1}{4\pi^2\kappa_i}
                  (\partial_1^2+\partial_2^2)|z|^{-2}
                                      +O((1+|z|)^{-5})
$$
off the origin. Its leading part is at least $c s^{-4}$ at these separations by the chosen support. The coefficient sums in each member of the pair are comparable with $s^2$, proving the lower bound. The upper bound is a constant. Contractions between different pairs are bounded by $C(1+|j-j'|)^{-4}$ by the same kernel bound. Consequently
$$
       \mathbb E_\nu\left\|
          \frac{1}{N_*\tau_s}\sum_j H_j^-(H_j^+)^{\rm t}
                                 -\operatorname{Ad}_P\right\|^2
                                     \le C/N_*+C i^{-c_2}.         \tag{3}
$$
This follows by expanding the square in the common frame and using the fourth moment pairings before the bounded density change. Rotate the comparison in (3) by $U_-^{-1}$ and $U_+$ pointwise. Replace each $H$ by its corresponding aligned reconstruction by (2) and Cauchy–Schwarz, in first norm, at a fixed inverse power cost. Clip the resulting estimator to a fixed matrix ball to get
$$
            \mathbb E_\nu\|\widehat P-
                 U_-^{-1}\operatorname{Ad}_P U_+\|^2\le C i^{-c_3}.
                                                                    \tag{4}
$$
It uses only the spatial reconstruction in the two measured components.

For clarity, $M^\pm$ each have fourth norm at most $C(1+\log D)$. Decompose the retained primitive into spatial distances from the sphere on dyadic scales $l$ from $m_*$ through $D$, with a final region at distances larger than $D$. Use smooth cutoffs with derivatives $O(1/l)$, separately on each bank. For the portion at distance $l$ the sum of squared spatial primitive norms in (7) of the packet proof is at most $C l$, and the sum for its differences at most $C/l$ including the cutoff. For the last region use the full bounds $C D,C/D$. Extend each term in time to its own length as in (9) there. The sum of squared projected curl norms of all its coefficients is at most $C$. The second and fourth moment identities then give a bounded fourth norm for the Euclidean length of the whole vector on this scale. To see the summation in the fourth norm, the paired products are bounded by a constant times the square of the sum of the diagonal contractions and all entry errors by $D^C i^{-1/2000}$ after summation. The colours are in a single bank frame, as allowed by those estimates. Sum the dyadic fourth norms. This proves the claimed bound.

Combining (2)–(4) using boundedness for the matrix error and the fourth norm of the true $M^+$ gives, with $M_{\rm obs}=\widetilde M^-+\widehat P\,\widetilde M^+$,
$$
  \mathbb E_\nu |M^-+\operatorname{Ad}_P M^+-U_- M_{\rm obs}|^2
                                                       \le C i^{-c_4}.
                                                                    \tag{5}
$$
Only the theoretical comparison has used the two unobserved site frames.

## Elimination of the unobserved common rotation

Use a measurable minimiser $O\in\operatorname{Ad}G$ for
$$
       |O(M^-+\operatorname{Ad}_P M^+)-M_{\rm obs}|.
$$
The minimum has the error in (5), since $U_-^{-1}$ is a competitor. The minimiser is a function only of the spatial reached links at time zero and the observed input data with the reconstruction seeds. The connector $P$ can be taken on the spatial zero row. Thus **every velocity of the packet calculation leaves this rotation fixed**, since all their moving links are outside the smaller time interval about zero. No derivative of a selected minimiser is required.

Rotate all the normalised cycle coordinates $\Xi$ in (13) of the packet calculation by $O$, and rotate the list of velocities by the same real orthogonal matrix on the colour components, at fixed values of the unvaried coordinates. The derivative identity is unchanged and the divergence identity now has $M_{\rm obs}$ in place of the common reading, with the additional mean square error from (5) multiplied by the cutoff. This is allowed in the weighted bound (14) there. The gauge-invariant packet reconstruction from the rotated cycles is unchanged since $O$ is a common adjoint action. For the integration by parts one can first disintegrate on all unvaried reached coordinates, or use Fubini in the varied links alone. In particular fixing the observed input and the independent seeds makes no additional change to the score at fixed $\mathcal R$.

Now cycle the three conditionally independent samples as in (13)–(16) of [the packet comparison](YM4_Packet_Suppression.md#cycling-three-conditional-copies), with the common data the two raw $L_0$ and the independent reconstruction seeds. In this argument $L_0$ denotes their joint observation. The common $M_{\rm obs}$ cancels identically. Use the packet kernel from the reached box, then remove the seeds since they are independent of the original field. This gives the comparison of the law of $\mathcal A$ given $\mathcal R$ with the one given $L_0$, in integrated variation $C(\log i)^{-1/2}$. Conditional contraction gives the comparison with the law given $S,L_0$ with at most a factor two. Apply the same quotient lift exchange as at the end of the packet calculation. This proves (1).

The result permits, for example, the cutoff limit before varying the physical packet size. The bound still depends on that size through $i$. At a fixed positive size this particular upper bound need not tend to zero with the cutoff.
