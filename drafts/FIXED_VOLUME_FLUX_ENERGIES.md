# Comparison of the magnetic sectors at fixed spatial volume

[Construction of the flux projections](FIXED_VOLUME_FLUX.md) · [Vacuum analysis](FIXED_VOLUME_VACUUM.md)

In any common limit of the transfer and magnetic projections the result below is

$$
 \operatorname{Tr}(P_m P)\le\operatorname{Tr}(P_0 P),\qquad
                 E_0(m)\ge E_0(0)=0 ,
 \tag{E1}
$$

where $P$ is the entire ground projection, $P_0$ the **trivial flux** projection, and an absent sector has lowest energy $+\infty$. Energies use the same vacuum subtraction. Strict inequality in every other surviving sector and $\operatorname{Tr}(P_0P)=1$ require further estimates.

## 1. A reflection property of the face density

Let $Q_K=B_K/b_{0,K}$ be the half-period operator divided by its norm. For an integer $l\ge1$ use the face probability measure

$$
       d\nu_{l,K}(U)=
       \frac{Q_K^{2l}(U,U)}{\operatorname{Tr} Q_K^{2l}}\,dU .
$$

It satisfies, uniformly in $l$,

$$
       \nu_{l,K}\le (\operatorname{Tr}Q_K^2)\,\mu_K
                  \le C_R(R)\,\mu_K.
 \tag{E2}
$$

Indeed in the diagonal eigenfunction expansion all weights decrease and the denominator is at least one. Thus a spatial face satisfying the sparseness and solvability tests of (M3) has probability $1-o(1)$ under every such law. This uses no cutoff estimates at increasing periods.

Reflect in the first spatial coordinate through two opposite planes of sites. Conditional on the links lying within both reflecting planes throughout the kernel integrals, the two spatial halves of the distinguished face are independent and identically distributed in reflected coordinates. To verify this, expand the trace of the finite product of half-kernels by Haar integration. Every plaquette is either in the fixed planes or belongs to one side. The plane plaquettes give a common factor and the remaining two products agree under spatial reflection. The cyclic identifications at the time faces preserve this division. Integrating the other variables separately proves the conditional assertion. Algebraically this power is also the contraction of $l$ copies of the original time period, equivalent to a periodic time length $lR$. The only probability estimate used on it is (E2) on one face.

Draw three halves $a,b,c$ independently with that common conditional law. Write $(a,b)$ for the spatial face obtained from $a$ and the reflection of $b$, sharing the fixed plane links. Each of $(a,b),(a,c),(b,c)$ has law $\nu_{l,K}$. With probability $1-o(1)$ all three faces pass (M3) and the spatial sparseness test, by (E2) and the union bound.

## 2. Flux addition across a cut

Write $u=(m_{12},m_{13})$ and $v=m_{23}$ for the transverse and tangential periods respectively. On the simultaneous good event,

$$
 u(a,b)=u(a,c)-u(b,c),\qquad v(a,b)=v(a,c)=v(b,c).
 \tag{E3}
$$

Choose lifts consistently on the common links and on each half. For the three pairs write $z_{ab},z_{ac},z_{bc}$ for their raw cochains and $C_{ab},C_{ac},C_{bc}$ for the closed repaired cochains. The raw combination $z_{ab}-z_{ac}+z_{bc}$ equals the raw cochain on $(b,b)$, by cancellation on each half and on the two fixed planes.

On $(b,b)$ use the reflection double of the restriction of $C_{bc}$ to its first half. This is closed since every three-cell belongs to one half and the two prescriptions agree on the shared tangential plaquettes. Its transverse periods are zero by cancellation of oppositely oriented halves, including for coefficients of order two. Subtract this double from $C_{ab}-C_{ac}+C_{bc}$. The result is closed and supported on the three repair supports and one reflected copy. Their union is in bounded neighbourhoods of at most four sparse sets. The grouping argument of [Section 3](FIXED_VOLUME_FLUX.md#3-repair-and-restriction-to-a-face) with $4k$ centres and joining distance $2r_1+10$ applies with the same $D$. Thus the difference has zero periods. This proves the transverse identity without assuming that $(b,b)$ is a typical sample.

For the tangential identity compare two faces on a half they share. The difference of repaired cochains there is closed in the interior and supported on bounded clusters near the marks. Every dual component meeting a plane midway through this half stays in its interior for sufficiently fine cutoff. It is a cycle in a contractible box and has zero intersection number with that plane. The tangential periods therefore agree. Reflection preserves the tangential orientation.

## 3. Fourier comparison

For a character $\chi$ of $\Gamma^2$ and $w\in\Gamma$ define $f(a,c)=1_{\{v(a,c)=w\}}\chi(u(a,c))$. By (E3),

$$
\begin{aligned}
 \mathbb E_{\nu_{l,K}}[1_{\{v=w\}}\chi(u)]
 &=\mathbb E[f(a,c)\overline{f(b,c)}]+o(1)\\
 &=\mathbb E\left|\mathbb E[f(a,c)\mid c,\text{ fixed planes}]\right|^2+o(1).
\end{aligned}
$$

The error is bounded by twice the probability of a failed triple. For fixed $l$ take the common limit using (M5) and the heat tails. Write $Q=T(R/2)$, $Z_l(u,w)=\operatorname{Tr}(P_{(u,w)}Q^{2l})$. It follows that

$$
  \widehat Z_l(\chi,w)=\sum_u\chi(u)Z_l(u,w)\ge0 .
$$

Inversion yields the exact difference

$$
 Z_l(0,w)-Z_l(u,w)
 =\frac1{|\Gamma|^2}\sum_\chi
    (1-\operatorname{Re}\chi(u))\widehat Z_l(\chi,w)\ge0.
 \tag{E4}
$$

Apply this first in direction one and then in direction two to remove the remaining $m_{23}$. Thus $Z_l(m)\le Z_l(0)$ for every $l$. On taking the $l$-th root and using the trace-class spectrum, the respective limits are $\exp[-R E_0(m)]$ and $\exp[-R E_0(0)]$. Taking the ordinary limit instead gives $g_m=\operatorname{Tr}(P_mP)\le g_0$. At least one $g_m$ is positive, hence $g_0\ge1$. This proves (E1).

For positive $l$ the functions $Z_l$ involve powers of a single limiting kernel. The cutoff was removed at fixed $l$. The limit in $l$ is the spectral projection of that kernel. No assumption on a joint cutoff and large-time limit has entered.

## 4. Restrictions on a tie

Suppose $g_0=1$. There is then a subgroup $H\le\Gamma$ such that

$$
                 g_m=1_{\{m\in H^3\}},\qquad g=|H|^3 .
 \tag{E5}
$$

Indeed $0\le g_m\le1$ and the multiplicities are integers. At fixed $w$ the function $u\mapsto g_{(u,w)}$ on $\Gamma^2$ has nonnegative Fourier transform by Section 3. If nonzero it takes value one at $u=0$. It is therefore an average of characters with probability weights. Its value equals one exactly where all characters of positive weight equal one. Hence every two-coordinate slice of the support is either empty or a subgroup.

The support is invariant under the spatial symmetries of the cube. The spatial cochain rule has this symmetry on the good event because any two allowed corrections differ by zero periods. The finite-cutoff traces with label indicators consequently have the symmetry up to $o(1)$ for each $l$ by (E2). Pass to the two limits. In particular the three subgroups on the coordinate axes agree up to inversion. Call this subgroup $H$. If a triple occurs, set any two of its entries equal to zero by the slice property. Thus each entry belongs to $H$. Conversely the slice with last entry zero contains both axes, hence $H^2$. The same holds with any other coordinate fixed at zero. The slice with last entry $w\in H$ now contains $(h,0,w)$ and $(0,h',w)$ for every $h,h'\in H$. Addition in that slice gives $(h,h',w)$. This proves (E5).

In particular if $\Gamma$ is nontrivial with smallest prime divisor $p_*$ of its order, $g_0=1$ and $g<p_*^3$ imply strict separation from every nontrivial surviving sector. Neither inequality on multiplicities has been assumed in (E1).

### A local test of equality

For any measurable $|h(a)|\le1$ of one spatial half of the distinguished face, allowing dependence on its boundary links, the same conditional calculation gives

$$
 \left|\mathbb E_{\nu_{l,K}} h(a)1_{\{v=w\}}\chi(u)\right|^2
 \le \operatorname{Re}\mathbb E_{\nu_{l,K}}1_{\{v=w\}}\chi(u)+o(1).
$$

In fact after adjoining $c$ the factor from the $b$ integration is the conjugate of the conditional mean in Section 3. Apply Cauchy–Schwarz and use $|h f|\le1$. The error is uniform in $h$. Multiply the Fourier inversion for the difference of the two indicator functions by $h$. Every contributing character has $1-\operatorname{Re}\chi(u)>0$. If $g_{(u,w)}=g_{(0,w)}$, its Fourier coefficient tends to zero by (E4). Thus

$$
 \lim_{l\to\infty}\limsup_K\ \sup_{|h|\le1}
 \left|\mathbb E_{\nu_{l,K}} h(a)
   (1_{\{m=(u,w)\}}-1_{\{m=(0,w)\}})\right|=0 .
 \tag{E6}
$$

Here and below the inner limit is on the common extraction. This is equality of the limiting half-face laws in total variation when the two ground multiplicities are positive and equal. More precisely take $\rho_{*,K}$ to be the uniform density matrix on the cluster of the first $g$ cutoff vectors. The distance in trace norm from $Q_K^{2l}/\operatorname{Tr}Q_K^{2l}$ to $\rho_{*,K}$ tends to zero in the indicated order by convergence of the finite energy cluster and the trace tail. Thus (E6) also holds directly for the face law of $\rho_{*,K}$ as $K\to\infty$.

For any tie with $g_m=g_0$, the two successive comparisons used in (E1) are equalities at the ground level. Any bounded observable confined to a common half in each of those two directions has identical ground averages in those sectors. This conclusion concerns bounded face observables. The argument does not identify arbitrary winding observables on the complete face.
