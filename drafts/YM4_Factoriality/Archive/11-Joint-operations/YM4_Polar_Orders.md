# The two vacuum orders without a sharp partition

Consider two separated polar regions in the [selected Wilson representation](YM4_Polar_Histories.md). The first algebra admits the compact near-face representatives of [the two-slot estimate](YM4_Polar_Operations.md#a-uniform-estimate-on-two-successive-compact-operations). The second can be the full polar algebra. Neither algebra is assumed commutative, and no sharp probability table or condition on the tensor rank of the operation is needed. Use $K=\inf_c\|A-c1\|$, $L=1+\log(R/d)$, and the [finite-interval energies $J,\gamma,C_\ell$](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides) of a Hermitian $A$ in the join. Then for every $\epsilon>0$
$$
             J\le C_\epsilon(\gamma+K^2 L^{-2+\epsilon}),
       \qquad D_A(s,d)\le C_\epsilon(d/s)
                                (\gamma+K^2 L^{-2+\epsilon}).    \tag{1}
$$
In particular the full (AL) holds when $K^2\le C_0 L^{2-\epsilon}J$, by applying (1) with a smaller exponent. The constants are for a fixed gap and the stated representation hypothesis. Work in units $R=1$ below.

The issue with two noncommuting groups is that the column on one end of an ordered product uses the adjoint. A bound by the **sum** of the two column norms cannot be tensored as a bound by the norm of the original joint column, even for Hermitian joint inputs. We first prove a bound using the smaller norm, with a power-small remainder. We then compare the actual and product correlations only close to meeting positions at an intermediate heat.

## A one-sided estimate in a polar region

Allow also the union of two copies of a polar region translated along its own axis $e$ in a short fixed interval. All the constants below are independent of the two displacements. Let $X$ be any centred complex operation in this algebra, $x=X1$, $x'=X^*1$. For a real averaging kernel $k$ on a fixed short interval of the line with $\|k\|_1\le C$, $\|k\|_\infty\le C n$ put $K_e=\int k(u)U_{ue}\,du$. For $n\ge1$ we have **both** inequalities
$$
  \begin{split}
       \|K_e x\|^2&\le C n\big(L^{-1}\|x\|^2+d^{1/16}\|x'\|^2\big),\\
       \|K_e x\|^2&\le C n\big(L^{-1}\|x'\|^2+d^{1/16}\|x\|^2\big).
  \end{split}                                                    \tag{2}
$$

Indeed at displacements on this line outside at most four intervals of radius $C d$ about the offset differences, small relative to the fixed aperture, locality gives
$$
           \langle x,U_{ue}x\rangle
                          =\overline{\langle x',U_{ue}x'\rangle}.
$$
Average first with a smooth symmetric probability kernel of width $\sqrt d$, using the distribution of the difference of two positions. Its density is at most $C/\sqrt d$. The two averaged squared norms therefore differ by at most $C\sqrt d(\|x\|^2+\|x'\|^2)$. By the forward cone the multiplier of that average is bounded below in modulus for $E\le d^{-1/8}$. Thus
$$
    \sum_{y=x,x'}\|1_{[0,d^{-1/8}]}(H)y\|^2
        \le C\min(\|x\|^2,\|x'\|^2)
                    +C\sqrt d(\|x\|^2+\|x'\|^2)=:B .             \tag{3}
$$

Use $m(tE)=tE|\widehat f(tE)|^2$ for a smooth even probability density $f$ in $(-1/32,1/32)$. In [the proof of (2)–(4) of the grid calculation](YM4_Polar_Concentration.md#energy-bands-for-a-subset-of-the-grid) take the sum for $x,x'$ by taking the Hermitian parts of $X$. Use just four exceptional intervals at every scale. Sum over $t$ between $d^{1/16}$ and $r/10$ for $r\ge c d^{1/32}$. The right side of that summed energy estimate is at most $C(B+d^2(\|x\|^2+\|x'\|^2))$ by (3) and rapid decay above $d^{-1/8}$. The number of scales is still comparable to $L$. The low-energy argument by three-dimensional averaging of the real energy correlation is unchanged. Thus on the bottom below one and on each dyadic band up to $d^{-1/32}$ the sum of the masses is bounded by $C(B+d^2(\|x\|^2+\|x'\|^2))/L$.

For the arbitrary kernel in (2) the time-averaged energy bound itself is
$$
     \sum_{y=x,x'}\|m(tH)^{1/2}K_e y\|^2
                      \le C n t\sum_{y=x,x'}\|m(tH)^{1/2}y\|^2
                             \qquad(d\le t\le c).                \tag{4}
$$
It uses the bounded difference density and the four exceptional intervals. For the band $[1/t,2/t]$ one can sharpen the right side to $C n t(B+d^2(\|x\|^2+\|x'\|^2))/L$ for $t\ge c d^{1/64}$ by the preceding band bound. Use (4) separately on all bands with $d^{1/16}\le t< c d^{1/64}$. Their sum is bounded by $C n d^{1/64}(B+d^2(\|x\|^2+\|x'\|^2))$ by (3) and rapid decay. Finally use the integrated multiplier at $t_*=d^{1/16}$ for the entire remaining tail, costing $C n d^{1/16}(\|x\|^2+\|x'\|^2)$. The lower bands sum geometrically and the bottom uses the first norm of $k$. This proves (2).

In particular the same dyadic summation in (4), now divided by $t$ and summed from $d$ upwards, gives
$$
       \|1_{[0,d^{-1/64}]}(H) H^{1/2} K_e x\|^2
                         \le \frac{C n}{L}(\|x\|^2+\|x'\|^2).    \tag{5}
$$
Use just $d\le t\le c d^{1/64}$ for the lower bound on each multiplier divided by $t$ on the left. No upper bound on the first moment of $x$ has entered.

## The corresponding bound for an interval word

Use a width parameter $b$ with $d\le b\ll1$. Put $L_b=1+\log(1/b)$. Use a finite sum of words
$$
              W(z)=\sum_{l,j} X_{lj} U(t_l z) Y_{lj}
                                              U((b-t_l)z),
                  \qquad 0\le t_l\le b ,
$$
in one polar group, or the union of two copies as above. The number of **distinct** lengths $t_l$ is bounded, and the index $j$ is unrestricted. Use the sum $\Gamma$ of the Haagerup norms of the two-slot inputs at each length. Include the reversed adjoint words with padding at the other end when needed. The upper-half-plane norms are at most $\Gamma$. Use $x,x'$ for the centred columns of $W(i), W(i)^*$ respectively. For $0<s\le1$,
$$
        \|T_s x\|+\|T_s x'\|
                 \le C(1+s^{-1})L_b^{-1/2}
                     \left(\min(\|x\|,\|x'\|)+b^{1/32}\Gamma\right).
                                                                    \tag{6}
$$

Use the real reordering and Taylor continuation of [the two-history calculation](YM4_Polar_Histories.md#two-interleaved-observations) with one entire word in each group, keeping the end padding. The opposite external argument is $-t-2bz$ since both total lengths are $b$. One can subtract the vacuum value at $i$ times $U(bz)$ from the word, without changing the centred columns. At spatial line displacements of commutation margin $g\ge\sqrt b$, the first derivative of the continued external function in a disc $c g$ is bounded by $C\Gamma^2/g$. The proof of (14) of the local current calculation uses just the upper norm in each order for this assertion. Thus the ordinary correlations of $x$ and the conjugate of $x'$ differ by at most $C(b/g)\Gamma^2$ at external time zero, by moving to the reversed boundary a distance $2b$. On the whole spatial averaging interval of width $b^{1/4}$ remove the four neighbourhoods of the offset differences of size $C\sqrt b$. Their total relative measure costs $O(b^{1/4})$. It follows as for (3) that the sum of the two masses through $b^{-1/8}$ is bounded by
$$
                C\min(\|x\|^2,\|x'\|^2)+ C b^{1/4}\Gamma^2 .
$$

Apply [the longitudinal estimate (5)–(6) for two histories](YM4_Polar_Histories.md#logarithmic-decay-for-one-group-at-two-times) with $b$ for the duration and the four exceptional intervals as in (2) of the multiple-history proof. Use dyadic times in $[b^{1/16},b^{1/32}]$ for averaging lengths $r\ge c b^{1/64}$. The sum of the $q_t$ costs the preceding low mass plus $C b^{1/16}\Gamma^2$, since above $b^{-1/8}$ the summed scalar weights cost $C b^{1/16}$. The same is true for the weighted sum of the $q_{2^j t}$ by summing first in $t$. The bottom argument with the extra three-dimensional average needs a little care: at large displacements the weights $q_g$ for $g$ larger than a fixed constant cost this same low mass plus $C b^{1/8}\Gamma^2$. Thus its remaining term $C t\lambda^2 q_g$ before summing the low bands is harmless. These estimates give the required band bounds. For $s\ge b^{1/128}$ the tail past the last band is exponentially suppressed. For $b^{1/16}\le s<b^{1/128}$ use the low mass estimate through $b^{-1/8}$ directly, the exponential tail, and $s^{-1}/\sqrt{L_b}\ge c$ in this range. At $s<b^{1/16}$ the remainder in (6) alone covers the original norm bound. This proves (6).

## A tensor comparison on the original, ordered column

Let $\mathcal Q_1,\mathcal Q_2$ be the two algebras. We may enlarge either to include one additional copy at a short displacement along its axis. Keep the uniform gap between the resulting groups. Write $\omega_*$ for the product vacuum and $T_t^*=e^{-t(H_1+H_2)}$ for the heat of its tensor representation, using the star on the heat here only to indicate that representation. We use finite algebraic tensors before bounded strong approximation. For
$$
     Z=\sum_l A_l\, T_{t_l}\, B_l\, T_{b-t_l},
                 \qquad 0\le t_l\le b ,
$$
where $A_l,B_l$ are joint tensors, put $D=\sum_l\|A_l\|\|B_l\|$ and denote by $Z_*$ the same expression with product actions and product heat. We take $t_l/b\in\{0,1/2,1\}$, or any fixed finite set of ratios in $[0,1]$. For every $\eta>0$ and $M>0$ one has
$$
     \big|\omega(Z)-\omega_*(Z_*)\big|
           \le C_{\eta,M}
               \big(L_b^{-1+\eta}\|Z_*1\|+L_b^{-M} D\big).       \tag{7}
$$
This uses no adjoint norm on the first term. For a single row one can take $t_l=0$ with right padding. Constants are uniform for two offsets within each group. When using a compact face algebra translated in space, take compatible spatial translates of the representatives and a common larger compact enclosure. Limits of the finite physical tensor words at other positions follow by continuity.

Here is the proof. Expand the joint tensors in their two groups, keeping the length index in both factors. In each group the domain is the finite sum, with sum norm, of the two-slot Haagerup spaces. On this domain the ordered map $R$ sends an input to its centred column $x$. It has norm at most one. Both heated end maps, the forward vector and the conjugate of the reverse vector, satisfy the estimate
$$
         C(1+s^{-1})L_b^{-1/2}
                                \big(\|R z\|+ b^{1/32}\|z\|_h\big)
$$
by (6). The argument at a scalar coordinate is linear in the original two-slot input, with the usual conjugation on a bra. By Hahn–Banach on the graph $z\mapsto(Rz,z)$ each such unit scalar coordinate splits into a Hilbert functional on $Rz$ and a remainder functional of Haagerup norm at most the displayed coefficient times $b^{1/32}$. The Hilbert norm is at most the displayed coefficient without this power. This works on the length sum, so the good terms keep cancellations between the different lengths.

On the compact side approximate the heated end map by its orthogonal projection to rank $e^{C_\eta s^{-5}}L_b^\eta$, with nuclear norm of the residual at most $e^{C_{\eta,M}s^{-5}} L_b^{-M-3}$. This is [the projection argument of (2)–(6)](YM4_Polar_Operations.md#a-uniform-estimate-on-two-successive-compact-operations) with retained energy $C_M(s^{-6}+s^{-1}\log L_b)$, applied separately to the bounded number of lengths. Padding causes no loss in the sandwich estimate, since it only adds heat on one side. The centring costs a single scalar range.

Use the simultaneous external continuation of the two words as in [the comparison of two histories](YM4_Polar_Histories.md#comparison-with-the-product-of-the-two-history-laws). Their common total length is $b$. At the real reordering the two entries at the intermediate time have the same placement in every summand, including when a slot is an identity. At the final imaginary placement the external argument is $-ib$ and the value of the two-centred pairing is exactly the difference on the left of (7). On the upper or reversed outer edges put heat $s$ on both ends. Project the compact end as above, and on each retained coordinate apply the two Hahn–Banach splittings. The good pair of Hilbert functionals acts on the joint product column with the vacuum removed **in each tensor factor**. Indeed this column is $(1-P_{\rm vac})\otimes(1-P_{\rm vac})Z_*1$ because both good functionals were taken on $R$, regardless of which end was reversed in the pairing. Its norm is at most $\|Z_*1\|$. Every term with a discarded scalar functional or the nuclear residual costs the product bound $D$ times the corresponding functionals' norms by [the two-slot slicing identity (7)](YM4_Polar_Operations.md#slicing-two-tensor-products-at-once). Apply that identity at each matched length before summing. Thus the edge bound is the right side of (7) times $e^{C_{\eta,M}s^{-5}}$, reducing the rank exponent if needed.

Near the tips all the estimates for existence can be taken at finite tensor length. For the numerical bound use the first rhombus in the proof of (8) of the polar operation calculation. The nonzero internal gaps have a fixed lower bound as fractions of $b$. The compact-side estimates at a complex gap then cost $\exp(C(b\rho)^{-5})$ by the two separate heat sandwiches and the slicing identity. An identity slot costs no complex internal gap. The unrestricted side needs only its row-column norm. The resulting narrow-strip and tip bounds, with $b$ for the duration, absorb the $L_b^{-M}$ cost exactly as in (8) there. This proves (7) for the stated application.

Two consequences will be used. For scalar-subtracted $A=A^*$ with $\delta_*=\langle A1,(1-T_d^*) A1\rangle_*$, the word $A^2 T_d-A T_d A$ gives
$$
      |\delta-\delta_*|\le C_{\eta,M}
                 \big(L^{-1+\eta} K\sqrt{\delta_*}+L^{-M}K^2\big).
                                                                    \tag{8}
$$
In fact its product column is $A(1-T_d^*)A1$. For two placements $A_u,A_v$ of the same tensor under the two independent axial motions, write $B_h=T_h-T_{2h}$. Then for $d\le h\le d^{1/256}$,
$$
 \big|\langle A_u1,B_h A_v1\rangle-
           \langle A_u1,(T_h^*-T_{2h}^*) A_v1\rangle_*\big|
          \le C_{\eta,M}\big(L^{-1+\eta} K\sqrt{\delta_*}
                                                   +L^{-M}K^2\big). \tag{9}
$$
Use $b=2h$ and right padding on the first term. In the product space the shifted columns have the same energy law as the original. There (AM) holds for the whole joint tensor by simultaneous translation of the two groups along their own axes. In particular $\|(T_h^*-T_{2h}^*)A_v1\|\le C\sqrt{\delta_*}$ for $h\ge d$. This proves (9) since $L_b$ is comparable to $L$ in the indicated range. In both formulas the original and shifted groups remain inside fixed small placement intervals.

## The interaction in the product space

Let the finite Hermitian joint tensor $A$ have vanishing slices against the two vacuum states. On the product vacuum put $a=A1$. It belongs to the tensor product of the two centred cyclic spaces. For kernels as in (2), let $a_K=(K_{e_1}\otimes K_{e_2})a$. For $n=O(L)$,
$$
    \int_{0<E\le d^{-1/64}} E\,d\mu^*_{a_K}(E)
        \le C\big(n^2 L^{-2}+ n d^{1/64}\big)\|a\|^2 .           \tag{10}
$$
Here $\mu^*$ uses total product energy. The two groups may be noncommutative, so one cannot freely replace just one factor of a joint tensor by its adjoint while preserving the norm.

On the centred cyclic space of each group let $S_i$ be the closed antilinear adjoint map, the closure of $X1\mapsto X^*1$, and $\Delta_i=S_i^* S_i$. The vacuum is separating on the algebra by bounded localisation and cyclicity in its spacelike complement. The adjoint map is closable also directly by pairing with the dense commutant columns. The centred space is preserved since the scalar vacuum component splits off in the graph norm. For the finite Hermitian tensor we have
$$
              \|(\Delta_1^{1/2}\otimes\Delta_2^{1/2})a\|=\|a\|. \tag{11}
$$
Indeed applying the two antilinear maps together gives the adjoint joint column, and taking their polar isometries preserves the norm. Only this joint identity is used.

Write $G_i$ for the positive form $\|K_{e_i}x\|^2$ on the respective centred cyclic space and $F_i$ for the form on the left in (5). The target spaces of these maps can be the full Hilbert spaces. With $a_0=C n/L$, $b_0=C n d^{1/16}$, the one-group bounds give the form inequalities
$$
     G_i\le a_0\,1+b_0\Delta_i,\quad
     G_i\le b_0\,1+a_0\Delta_i,\quad
     G_i\le C\,1,\quad F_i\le a_0(1+\Delta_i).                  \tag{12}
$$
They extend by the graph closure. The part of (10) from the first energy is bounded by the $F_1\otimes G_2$ form, by dropping the constraint on the second energy. Split $a$ at the spectral values $d^{1/32}$ and $d^{-1/32}$ of $\Delta_2$, paying at most a factor three in the square.

On the middle interval $G_2$ is bounded as a form by $C a_0$ times the identity and also by $C a_0\Delta_2$, by the two different bounds. Thus the contribution is at most $C a_0^2$ times the sum of the norm squared and the joint square in (11). On the bottom interval $G_2\le C n d^{1/32}$ and $F_1\le C d^{-1/64}$ by the cutoff. On the top interval use $F_1\le d^{-1/64}G_1$ and $G_1\le b_0\,1+a_0\Delta_1$. The $\Delta_1$ form there is at most $d^{1/32}$ times the joint form in (11). All the restricted joint norms are bounded by (11) itself, since the cuts commute with the joint positive operators. The resulting cost is at most $C n d^{1/64}\|a\|^2$ on both outer pieces. Interchange the two indices for the second energy. This proves (10).

## Comparing the averaged columns at an intermediate heat

We first normalise to $\delta\le1$, $K\le L^{1-\zeta}$ for fixed $0<\zeta<1/4$. Choose the loss in (8)–(9) smaller than $\zeta/4$ and $M$ large. Then $\delta_*\le C$ by (8). It suffices for the interaction estimates below to have $\delta_*\le C$, $K\le C L^{1-\zeta}$ and vanishing product marginals. For such an interaction all its small placements have $\delta(u)\le C$ by (8). The product space band sum gives $\|a\|^2\le C L$ for that component. This uses the product comparison by the two independent axes and the ordinary low-mass bound (B) with common spatial translations.

We will also use $J(u)\le C(1+\log L)$ uniformly on the fixed short placement intervals. Reproduce the energy column on $E\le\lambda$ along the **common parameter** moving both groups on their own axis, with degree $C(1+\lambda+\log L)$. The average square is bounded by $C d(1+\lambda+\log L)$ by the real Gram vanishing in (AM) and the uniform initial bound. The vector Taylor error is at most $C\sqrt{d\lambda} e^\lambda 2^{-n} K$ by [the analytic vector estimate (8)](YM4_Polar_Operations.md#displacements-of-joint-kernels), using just the plain $O(K)$ bound. Integrating against the heat proves the stated $J(u)$ estimate. All shifts are on smaller intervals leaving spare margins.

Take now independent reproducing kernels in the two displacement parameters with degree $n$ between a sufficiently large constant times $1+\log L$ and $C L^\tau$, where $\tau>0$ will be chosen sufficiently small depending on $\zeta$. Use the same kernels in the product theory. Write $A_K$ for the resulting actual averaged operation. At $h=d^{1/128}$,
$$
       h^{-1}\langle A_K1,B_h A_K1\rangle
            \le C\left(\frac{n^2}{L}+n L d^{1/64}
                   +n L^{-\zeta/4}(1+\log L)\right).            \tag{13}
$$

Indeed in the product space (10) bounds this quotient by its first two terms up to an exponentially small tail: $B_h(E)/h\le E$ and the cutoff energy is $d^{-1/64}$. We bound the error on changing the probability law. For two placement pairs $u,v$, set $r=\min_j|u_j-v_j|$. The measure in the four placement variables with **absolute** weight of the four kernels has mass $O(1)$ and gives $r$ a density bounded by $C n$, by the first and supremum norms of the kernels. On $r<h L^{\zeta/3}$ use (9). Its absolute bound is $C L^{-3\zeta/4}$, so the error divided by $h$ on this part is at most $C n L^{-5\zeta/12}$.

For $r\ge h L^{\zeta/3}$ all cross commutations of the two whole operations hold with a time margin at least $c r$. In the actual and product theories separately, [the frequency difference estimate (2)](../09-Boundary-inequalities/YM4_Frequency_Pairing.md#the-two-heat-times-in-the-signed-comparison) gives
$$
       |\operatorname{Re}\langle A_u1,B_h A_v1\rangle|
                      \le C(h/r)^2(1+\log L).
$$
To check the norm used there, the mass of each energy band is $O(1+\log L)$ by $J(u)$, the tail above $1/d$ and the bottom estimate (B). Therefore the dyadic supremum of the single heat differences is $O(1+\log L)$, by summing their scalar band suprema. The product bound is at least as good by (AM). Integrating $C n h r^{-2}(1+\log L)$ from the separating threshold to infinity proves (13). This step compares only a scalar with a short effective spatial range. Comparing the two full norms of the unsmoothed translated inputs would not give the factor $h$.

## The comparison

First retain only the interaction in the product decomposition of $A$. The scalar and the two individual marginals are discussed below. Take $0<\tau<\zeta/8$ and $n=\lceil C' L^\tau\rceil$. Reproduce the column of the interaction with multiplier $(B_h/h)^{1/2}$ on $E\le C'' L^\tau$. The analytic vector estimate just used is available in each separate displacement with the others real. Give the other group zero spatial velocity in the two-parameter argument, keeping the strictly ordered time velocities. The cost of the two successive Taylor remainders is at most
$$
                    C\sqrt{C''L^\tau}\exp(C'' L^\tau) 2^{-n}K .
$$
Indeed $B_h(E)/h\le E$, so no inverse power of $h$ appears in this error. Choose $C'$ large in terms of $C''$. By (13) the resulting original interaction satisfies
$$
           \int_{0<E\le C'' L^\tau} E\,d\mu(E)\le C L^{-c_\zeta}
                                                                    \tag{14}
$$
for some $c_\zeta>0$, since $B_h(E)/h\ge c E$ on that interval. This is an estimate at the original placements, including their complete tensor coefficients.

For the full input the product drop splits into the two marginal drops and the interaction drop by orthogonality in the product theory at both times. By (8),
$$
                \delta_*\le 2\delta+C L^{-2+2\eta}K^2
$$
with the chosen $\eta<\zeta/4$, increasing constants as needed. The marginal drops are their actual one-group drops, so (AM) bounds all their finite-interval squares by $C\delta_*$. All component suprema are at most $4K$, by the product state slices. Thus (14) gives the bound $C\delta+O(L^{-c'_\zeta})$ for the part of $C_\ell$ below $C''L^\tau$ at $\ell\ge L^{-\tau}$. The upper tail of the original input is at most $C e^{-c C''}J$ by (B).

For $\ell<L^{-\tau}$ use the common-parameter reproduction with degree $C\lambda$ for $\lambda\ge1/\ell$. The bound for the initial drop of **each moved input** is $C(\delta+ L^{-3\zeta/2})$ by two uses of (8), since the product value is unchanged by these motions. Consequently the initial mass with weight $1-e^{-dE}$ below $\lambda$ is at most
$$
            C d\lambda(\delta+L^{-3\zeta/2})
                             + C d\lambda e^{-c\lambda} K^2.
$$
Use the dyadic multiples of $1/\ell$ with exponential weights to bound $C_\ell$ by $C\delta+O(L^{-c'_\zeta})$ in this range as well. Choose $C''$ large to absorb the preceding tail. This gives $J\le C_\zeta(\delta+1)$ under the stated normalisation. For a general input divide by $(\delta+K^2 L^{-2+2\zeta})^{1/2}$. Undo that scaling and absorb $\delta\le C\sqrt{\gamma J}$ from the finite-interval argument. Taking $2\zeta\le\epsilon$ proves (1). The tensor bounds pass by bounded strong approximation as before, and larger $d$ are covered by increasing the constant. No probability positivity has been assumed for an individual operator-valued two-slot insertion.
