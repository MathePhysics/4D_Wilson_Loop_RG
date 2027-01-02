# Joint operations in separated polar regions

The estimates here concern the same selected Wilson vacuum and [polar geometry](YM4_Polar_Histories.md) in units $R=1$. Take any fixed finite number of groups at a fixed positive mutual gap. The algebra $\mathcal Q_j$ of group $j$ is contained in the algebra generated in its polar region. In **one** of the groups allow the full polar algebra without a restriction on its microscopic action. In each other group allow any algebra with representatives on fixed compact parts of the near time face as in [the compact representation theorem (1)](YM4_Sharp_Slices.md#a-normal-product-with-a-time-margin). In particular these other groups can contain all the genuine sharp Wilson measurements. Separate common real spacetime translations of the compactly represented algebras are allowed as long as the stated geometry applies to the final assignments. The representatives are required before those translations.

For any Hermitian $A$ in the join of these algebras put $K=\inf_{c\in\mathbb R}\|A-c1\|$, $\delta=D_A(0,d)$, $L=1+\log(1/d)$. For each $\epsilon>0$ one has
$$
        D_A(s,d)\le C_\epsilon\frac d s\,\delta
                   +C_\epsilon d\,L^{-1/2+\epsilon} K\sqrt\delta ,
                  \qquad d\le s\le1 .                           \tag{1}
$$
Thus (AL) holds, for example, for $K^2\le C_0 L^{1-2\epsilon} J$, with $J$ of [the adjacent interval comparison](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides). There is no cost for the number of terms in a decomposition of $A$ or the dimensions of the algebras. A concrete instance with the unrestricted group is
$$
                    A=\sum_i P_i B_i ,
$$
where $(P_i)$ is a genuine sharp partition in one polar region and the $B_i$ are arbitrary Hermitian operations in a second separated polar region. They need not commute with one another. There is no common Euclidean probability table specifying the $B_i$. When all groups are sharp, the [stronger estimates (20) and (23)](YM4_Polar_Histories.md#a-finite-drop-bound-at-every-length) are available.

## A uniform estimate on two successive compact operations

For an algebra $\mathcal Q$ with compact representatives use its algebraic tensor square with the Haagerup norm
$$
      \|Z\|_h=\inf_{Z=\sum_i A_i\otimes B_i}
              \left\|\sum_i A_i A_i^*\right\|^{1/2}
              \left\|\sum_i B_i^*B_i\right\|^{1/2}.
$$
The infimum concerns a single group only. Write $U(t)=e^{itH}$, and put
$$
          W_Z(z)=\sum_i A_i U(dz) B_i,\qquad W_Z=W_Z(i).
$$
This is a row times a diagonal propagator times a column. In particular its norm at every upper parameter is bounded by $\|Z\|_h$. The reversed adjoint word has the same bound. For a linear map $F$ write $\nu(F)$ for the infimum of $\sum_i\|\ell_i\|\|v_i\|$ over representations $F(Z)=\sum_i\ell_i(Z)v_i$. We will use
$$
       \nu\big(Z\longmapsto T_s W_Z T_s\big)
                 \le \exp(C s^{-5}),\qquad 0<s\le1,\quad 0<d\le1. \tag{2}
$$
The target norm is operator norm. We give the argument for the uniformity at the coalescing internal times.

First the row and column may be lifted with their respective matrix norms up to an arbitrarily small increase. The compact near-face algebra in the Hilbert ultraproduct, restricted to the commutant of the physical projection, maps by a $*$-homomorphism onto its physical image. The same quotient assertion holds at all finite matrix sizes by passing to matrices over this homomorphism. Kaplansky approximation and diagonalisation on the separable physical space give the matrix lifts on the original compact factors. Use rectangular corners of square matrices. Site-gauge averaging preserves the two required actions on invariant vectors and does not increase either matrix norm. This uses all the entries of each row or column at once.

Use the [ordered product calculation (2)](../08-Currents-and-forces/YM4_Local_Current.md#the-time-order-including-collapsing-gaps) for each fixed finite presentation. In the physical matrix elements we thus have the original Wilson insertions of the row and column with a single time gap $d$, including the end heat on each side. In particular a sum of such products may be regarded as one compact interval packet. We claim the large-heat comparison
$$
   \|T_{s_*} W_Z T_{s_*}\|
       \le C\,D^{1-\alpha}
                   \|\widehat T_c\,\widehat W_Z\,\widehat T_c\|_2^\alpha ,
       \qquad c,\alpha>0.                                       \tag{3}
$$
Here $D$ is the product of the bounds on the lifted row and column, $s_*$ is fixed large, and the hats use the full transfer on a fixed comparison cube in excitation units. The comparison is on the lifted pairs, before requiring a linear choice of representatives.

We detail the changes to [the compact interval proof (28)–(29)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors).

* Keep the row and column together in each time cell. For fixed powers the physical matrix elements of alternating packets use the given reducing actions and the ordered product identity. One can use the two Hermitian parts of the sandwich, with adjoints reversing the whole packet. On the original periods apply time trace Hölder to the **scalar interval kernel after contracting the auxiliary indices**, followed by spatial reflection and shortening as in [the interval argument in the construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1154). The time length assigned to the cell includes the internal gap. The same end factors with the selectors occur as for a single compact operation. No trace of the identity on the auxiliary space is taken. The contraction of the two rows of insertions is an ordinary finite sum at every fixed presentation.
* Use the [displaced array (3)–(6)](../10-Time-faces/YM4_Face_Operators.md#a-displaced-array) with the time width chosen once, large enough for the eight displaced packets at one level to have gaps exceeding $4$ between their starting times. Choose the spatial comparison side much larger still. In each cross-section transfer estimate an occupied part with both insertions in it can be treated by the same normal-direction bound. Indeed after the auxiliary axial subdivisions used in [the quantum packet bounds](../10-Time-faces/YM4_Face_Operators.md#translation-estimates-for-a-quantum-insertion) all copies have a common time normal. At any time the matrices acting in different spatial copies act on disjoint link factors. Give each copy its own auxiliary space between its row and its column, propagating by the excitation heat times the identity there. Their combined map between the empty times has norm at most the product of the individual row and column bounds. This remains true when the time intervals of different copies overlap. At a reflected or adjointed copy the two bounds may interchange. Reserve one **empty** interval for the trace with no open auxiliary index. Its trace is bounded at the fixed comparison periods. Equivalently, in the spatial transfer across a whole occupied region use the change of transfer for the two matrices with their common auxiliary leg, bounding the resulting ordinary time evolution between the two open boundaries before closing the trace. For the norm of this spatial transfer one can double the whole occupied region and use the same estimate with reflected copies. Disjoint spatial supports and the empty time interval persist under this doubling. Thus the real estimates and the estimates for the three analytic offsets cost $C D^n$ for $n$ packet occurrences. Fixed-cutoff finite rank approximations can be taken before duplicating any given array.
* At separated offsets, reserve $c$ on both sides of each whole packet. Its excitation kernel then costs $\|\widehat T_c\widehat W_Z\widehat T_c\|_2$ by trace Hölder. The same cost holds for the reversed adjoint. On the comparison transfer take the ordered limit first at fixed $d>0$ by energy truncation inside the gap and at both ends. The shorter positive traces bound the tails at fixed gap. No uniform estimate on the internal truncation is needed. The product map of the lifted row and column with the diagonal internal heat has norm at most $D$ also on this transfer. Interpolation of the three offsets and the array root give (3), with constants independent of $d$. Compatible rounding can be done at each fixed $d$.

For clarity about the finite-rank argument, work on the linear span of lifted products with the corresponding row-column norm, using block rows and columns to add them. Both the comparison map and the physical map are linear there. Relations on the physical space need not hold on the comparison cube. A fixed comparison extraction and energy basis can be used for the whole lifted space. Restrict the comparison matrix to energies through $E$ on both ends, of dimension at most $\exp(C E^{5/6})$ in matrix entries by the fixed-period heat count of (29). A unit basis with dual coordinate norms one in this finite-dimensional quotient gives a section with norm at most twice that dimension. On the residual of the section the comparison sandwich costs $e^{C E^{5/6}-c'E}$ by the two outer heat tails. Apply (3), then interpolate the physical residual between $s_*$ and zero by the contraction bound on the lifted products. The resulting image of the physical unit ball of $\|\cdot\|_h$ at heat $s$ is within
$$
                         e^{C E^{5/6}-c''s E}                    \tag{4}
$$
of a **fixed** subspace of dimension at most $e^{C E^{5/6}}$. Here lift any one presentation with cost at most twice its physical infimum. The subspace comes from the whole lifted space, so no linear selection of these individual lifts has been made. Projecting onto that subspace in the target by a unit basis and Hahn–Banach costs at most the dimension and gives a linear approximant on the physical domain. For a rank $q$ map its nuclear norm is at most $q$ times its operator norm by the same basis argument. Sum the differences of the approximants at successive dyadic $E$ using (4) to obtain (2). The single-row assertion follows by the same proof with one operation.

## The gain on the two ends

The map at a group which need not have compact representatives still has the estimate
$$
  \big\|T_s (W_Z-\omega(W_Z)1)1\big\|
       \le \frac{C(1+s^{-1})}{\sqrt L}\,\|Z\|_h,\qquad 0<s\le1. \tag{5}
$$
The adjoint statement also holds. To see it apply [the proof of (4)–(6) for two times](YM4_Polar_Histories.md#logarithmic-decay-for-one-group-at-two-times) with $\|Z\|_h\le1$. The crossed copies have the same commutation margins. Each ordered product of the two words is bounded by one for upper internal and external parameters. Thus (3) there costs just $C g^{-2}$ for the second derivative on a smaller common disc, by the real gluing and Taylor integration with presentation bound one. On the horizontal edges use exactly the two spectral estimates with $q_g$ there. The resulting (5) of that proof holds with the same negligible term with $K=1$, without any probability representation for this group. The two norms before centring are at most one. The averaging and band summation give (5) here, using the norm bound for $s<d^{1/8}$ as necessary. This argument also works at a single row with the usual operator norm.

For a compactly represented group the nuclear norms of the two centred column maps are at most
$$
                  e^{C_\epsilon s^{-5}} L^{-1/2+\epsilon}.       \tag{6}
$$
Indeed the residual estimate (4) from (2) has nuclear version $e^{C E^{5/6}-c sE}$ for $E\ge C's^{-6}$ by summing the later dyadic differences. Add the one-dimensional vacuum subtraction. Use $E=C_0(s^{-6}+s^{-1}\log L)$ with $C_0$ large. The rank is at most $e^{C_\epsilon s^{-5}}L^\epsilon$ by Young's inequality. On the finite range use (5), projecting in the column Hilbert space with norm one. Use the nuclear residual for its complement. This proves (6) and its single-row version.

## Slicing two tensor products at once

A scalar functional $\phi$ of norm at most one for $\|\cdot\|_h$ has states $p,q$ of $\mathcal Q$ such that
$$
               |\phi(A,B)|\le p(AA^*)^{1/2}q(B^*B)^{1/2}.        \tag{7}
$$
Indeed first seek the inequalities $2\operatorname{Re}\phi(A,B)\le p(AA^*)+q(B^*B)$ simultaneously. If a finite collection were inconsistent, separate its compact convex set of right sides from the translated positive orthant. This gives nonnegative weights contradicting the row-column bound for the sum with their square roots placed on the two entries. The maxima over the two states are the two positive operator norms. Compactness gives all the inequalities. Phases and reciprocal rescaling give (7). Consequently the bilinear form factors as
$$
       \phi(A,B)=
          \langle\pi_p(A)^* \xi_p,\ D\,\pi_q(B)\xi_q\rangle
$$
with a contraction $D$, by descent to the two cyclic Hilbert spaces of the states.

Given two finite tensors $A,B$ on all the groups, apply one such functional to the corresponding pair of factors in each group except possibly one. The result, if scalar, is bounded by $\|A\|_{\min}\|B\|_{\min}$. If one group remains, the tensor in its two slots has Haagerup norm at most this same product. Indeed tensor the cyclic representations and the contractions over the groups already used. Take the vacuum row on the first tensor, the intervening contraction, and the vacuum column on the second. These form a row and column over the remaining algebra with the asserted norm bounds. Only finite-dimensional auxiliary subspaces are needed, by taking the spans of the finitely many vectors in the two tensor expansions before applying the contraction. This proves the assertion without replacing either original tensor by its projective norm. The single-slot version uses ordinary bounded functionals and their norm-preserving vector representations.

For the physical groups the minimal norm on finite tensors is their actual operator norm. Indeed [normal and faithful multiplication (1)](YM4_Sharp_Slices.md#a-normal-product-with-a-time-margin) splits off one compactly represented group at a time. For the other side take the join of slightly enlarged double cones of the other groups with spare margins. The vacuum separates this join by bounded enclosure, so the first variant of (1) with exterior wedge cyclicity applies. If the compact algebra is translated, apply the split before translation, translating the other side back as well. This argument uses no compact representation for the last group.

## Displacements of joint kernels

Use a finite self-adjoint tensor sum $A$ with its scalar removed, and let $A(u)$ move group $j$ by $u e_j$. Let $c_0$ be the product of the vacuum states evaluated on $A$, and let $\delta_*$ be the product-state drop, computed with a copy of $T_d$ in each group. On a fixed disc about zero the same continuations as in [the displacement estimates (21)](YM4_Polar_Histories.md#continuing-the-displaced-probabilities) give
$$
 \begin{split}
       \big|\langle A(u)1,(1-T_d) A(u)1\rangle-\delta_*\big|
                         &\le C_\epsilon L^{-1+2\epsilon} K^2,\\
           \|T_1(A(u)-c_0)1\|&\le C_\epsilon L^{-1/2+\epsilon} K .
                                                                    \tag{8}
 \end{split}
$$
Here and below the scalar continues from the real diameter, and the second estimate is on a holomorphic vector.

For the first assertion use two copies of the original tensor. At a single group use the paired entries in their original order in $W_Z(z)$ and centre them by subtracting $\omega(W_Z(i))U(dz)$. For the part without a gap use their product and its vacuum subtraction. The all-scalar terms give $\delta_*$. Terms with exactly one centred group give zero. Reorder different groups on the small real rectangle in the two motion parameters
$$
              \big(6j(v+w),(v-w)e_j\big).
$$
No change in order is made inside a group. The continuation in the gap and in one motion parameter at a time is as in (21) of the polar history calculation. Finite expansions suffice for its existence. We explain the bounds with the tensor norms.

On the outer edges of the second rhombus each intervening spacetime propagator supplies an ordinary heat at both ends of length $s\ge c\rho$, with $\rho$ the distance to the nearer tip in real coordinate units. For a compactly represented intervening group expand its sandwich into the summable maps of (2), including the simple centring term. At a compactly represented end use (6). Contract each tuple of scalar coefficients jointly by (7) and its tensor consequence. The fixed vector and operator parts left in the chain multiply at cost at most the product of their norms. If the unrestricted group is present, the remaining two-slot input to that group costs at most $K^2$ in the Haagerup norm after the coefficient norms have been taken out. Use (5) if it is at an end, and the row-column contraction bound if it is intermediate. Thus the two centred ends together supply $L^{-1+2\epsilon}$ and the heat costs at most $\exp(C_\epsilon\rho^{-5})$ after increasing the constant. If $s$ is small enough to make this bound larger than the plain norm bound it still applies.

On the tip portions use the first deformation in the proof of [the bound (3)](YM4_Polar_Histories.md#two-interleaved-observations). Here the internal time $dz$ can also have real part, with internal heat at least $c d\rho'$ on the edges of that first rhombus, $\rho'$ its own distance parameter. On a compactly represented group use the single-slot estimate (2) with a fraction of $d\rho'$ on each side of each entry. This is possible also at the vacuum ends since the vacuum is invariant. The two scalar coefficients on the same group multiply to a functional of Haagerup norm at most their norm product, by (7) or the row-column inequality. Keep any unrestricted group as before. The bound after summation is $K^2\exp(C(d\rho')^{-5})$ up to constants. The tip suppressor on this first deformation gives $K^2\exp(C d^{-6})$ in the narrow strip. On the second rhombus that strip touches the edges only at $\rho=O(d)$. The seventh-power suppressor there absorbs this cost with the required logarithmic gain. This proves the first estimate on separate discs.

For the vector expand the active groups at a single row after taking out the product mean. On either half of a separate disc, order the active groups by the imaginary parts of their translated times. The leftmost propagator retains an initial positive heat from $T_1$, and the rightmost active group acts on the vacuum. Use (6) at that last group if compactly represented, otherwise (5). Use (2) at all other compact groups. The single-slot slicing assertion bounds the remaining tensor, so this costs at most $C_\epsilon K L^{-1/2+\epsilon}\exp(C_\epsilon \rho^{-5})$ on the edges. Suppress the tips. The separate Chebyshev argument of (21) gives (8) on the pure spatial disc.

Finally apply [the reproduction argument (22)](YM4_Polar_Histories.md#reproduction-on-the-displacement-interval) with $K L^{-1/2+\epsilon}$ in place of $K/\sqrt L$. It uses the commutation intervals between the whole translated observations, which follow from the separate polar axes and the fixed intergroup gaps. This proves (1) for the finite sums. Kaplansky density for the norm closure of the algebraic tensor products gives strong approximation on the Hermitian ball with the same bound. Approximate the scalar-subtracted input by this ball and use continuity of the two heat drops on the vacuum. The constant in (1) is independent of the summands at every stage of this approximation.

For $J$ as in (1), $C_r\le(r/d)D_A(r,d)$ gives $J\le C_\epsilon(\delta+K L^{-1/2+\epsilon}\sqrt\delta)$. Under the stated bound on $K$ absorb the square root of $J$ by the elementary product inequality. This yields $J\le C'\delta$, which gives (AL) by spectral integration. For original length units the second term of (1) has $d/R$ in place of $d$.

### When the other groups are all sharp

There is a shorter proof in this case that avoids the two-slot compact quantum estimate. Use finite partitions in the sharp groups and an arbitrary operator $B_{\boldsymbol i}$ of norm at most $K$ at the last site for each tuple. On the outer edges in the preceding proof the intervening sums over sharp histories cost (27) of the local current calculation. At an end the sum of the norms of the centred heated columns costs at most $e^{C_\epsilon s^{-5}}L^{-1/2+\epsilon}$. Indeed the finite-rank and dyadic variation estimates of (29) there are on the supremum norm of the table. At rank $e^{C E^{5/6}}$ use the norm $C(1+s^{-1})/\sqrt L$ from (4) of the polar history proof with $K\le1$ and norm majorant $N=1$. Take $E=C_0(s^{-6}+s^{-1}\log L)$ and sum the remaining variation as in (6). The unrestricted group contributes the two operators $B_{\boldsymbol i},B_{\boldsymbol j}$, of product norm at most $K^2$, with (5) whenever it is at an end. On the first deformation use the separate sharp summations of (3) of the polar history calculation. This gives precisely (8) and (1), including for controlled operations with mutually incompatible choices at the unrestricted site. No representative for those choices on a common set of microscopic links has been used.

## The exact Hilbert–Schmidt gain on a sharp group

For a polar group of genuine sharp measurements let $\mathcal R$ be its abelian algebra and take all its translates by small amounts on one spatial line. They are simultaneously sharp on a compact row, by the common row representation, first at compatible placements and then by continuity. One has the stronger estimate
$$
    \left\|T_s|_{\overline{\mathcal R1}\ominus\mathbb C1}\right\|_2
                          \le e^{C s^{-5}}/\sqrt L,\qquad 0<s\le1 . \tag{9}
$$
The norm is Hilbert–Schmidt on the complex space. For fixed $s$ the scaled maps also have the following two properties.

* Their output tails in Hilbert–Schmidt norm outside a common finite-dimensional subspace can be made uniformly small.
* On functions supported on any event of probability $o(1/L)$ their Hilbert–Schmidt norms, after centring and multiplication by $\sqrt L$, tend to zero.

Here is the key simplification. Average in **space at one time**, taking
$$
                K_r=\int_{-r/2}^{r/2} U_{u e}\,
                         \frac{e^{-u/r}\,du}{2r\sinh(1/2)}
$$
with $r>0$ a fixed small constant depending on $\kappa$. For a centred real column $a$ in the group,
$$
                         \|K_r a\|^2\le C\|a\|^2/L .             \tag{10}
$$
Indeed the one-row proof of [the band bound (4)](YM4_Polar_Histories.md#logarithmic-decay-for-one-group-at-two-times) applies to arbitrary self-adjoint observables in a polar algebra with $N=\|a\|$, by the spectral gluing for a single row. Thus each band between $1$ and $d^{-1/8}$ and the whole bottom below $1$ have mass at most $C\|a\|^2/L$. For a dyadic $t\in[d^{1/8},c r]$ take the energy multiplier $m(tE)=tE|\widehat k(tE)|^2$ with $k$ a smooth real even probability density supported in $(-1/32,1/32)$. Its real autocorrelation vanishes on the line for $C_\kappa t<|u|\le r$ by the time margins in (AM). The density of the difference of two averaging positions is at most $C/r$. Consequently
$$
      \|m(tH)^{1/2} K_r a\|^2
             \le C (t/r)\|m(tH)^{1/2}a\|^2 .                   \tag{11}
$$
For $t\ge d^{1/16}$ the last square is at most $C\|a\|^2/L$ by dyadic summation and rapid decay above $d^{-1/8}$. This bounds the averaged bands $[1/t,2/t]$, since $m$ is bounded below there in the scaled argument. The remaining tail above the last band is controlled in a single step using the integrated multiplier $m_{t_*}$ of (AM) at $t_*\asymp d^{1/16}$. Its averaged square costs $C (t_*/r)\|a\|^2$ and it is bounded below above $1/t_*$. The bounded lower energy interval costs $C_r\|a\|^2/L$ directly. Summing (11) proves (10). Complex functions follow by real and imaginary parts. For $d$ above a fixed threshold use contraction with an enlarged constant.

The averaged columns are in the **same measured row space of a fixed compact box**. The Fourier multiplier of $K_r$ has modulus at least $c/(1+r|p_e|)$ by direct integration. Hence $D_s=T_{s/2}K_r^{-1}$ is bounded by $C(1+r/s)$ by the forward cone, where the inverse is only used in this bounded product. Factor the map as
$$
      \sqrt L T_s a
             =D_s\,(T_{s/2}|_{\mathcal K})\, \sqrt L K_r a ,     \tag{12}
$$
with $\mathcal K$ the common closed measured row space, using all these sharp groups and translations in the given box. The middle map is Hilbert–Schmidt by [the compact row estimate (10)](YM4_Sharp_Slices.md#compactness-with-only-the-vacuum-norm-of-a-hermitian-observable). This proves (9) and the first tail property. For a centred version of a function supported on a set of probability $p$ and of initial second norm at most one, the ordinary first norm of $\sqrt L K_r a$ is at most $2\sqrt{Lp}$. Its second norm is bounded by (10). Approximate each fixed row vector by bounded readings to see that the adjoint of this last restricted map tends strongly to zero if $Lp\to0$. Approximate the middle map by a finite-rank one in Hilbert–Schmidt norm. This proves the second tail property. The same arguments apply to a polar group enlarged by translations of size $O(d)$, with adjusted width and fixed smaller $\kappa$.

## Comparing with measurements chosen after seeing the sharp label

Let $P_\alpha$ be the projections of any sharp partition in the first polar group, $p_\alpha=\omega(P_\alpha)$. In the other, possibly unrestricted, polar group choose a **different** projection partition $(Q_{\alpha k})_k$ at every $\alpha$, with $q_{\alpha k}=\omega(Q_{\alpha k})$. The only fixed separation is between the two groups. Put
$$
        \pi_{\alpha k}=\omega(P_\alpha Q_{\alpha k}),\qquad
        \mu_{\alpha k}=p_\alpha q_{\alpha k}.
$$
Both are probabilities, although $\mu$ need not be a product on the displayed indices. On the positive denominators,
$$
          \sum_{\alpha,k}
               \frac{|\pi_{\alpha k}-\mu_{\alpha k}|^2}
                          {\mu_{\alpha k}}\le C/L^2 .            \tag{13}
$$
The sum over any of the following restrictions is $o(L^{-2})$.

1. The retained $\alpha$ have total probability $o(1/L)$.
2. At each $\alpha$ the retained $k$ have total $q_{\alpha k}$ probability $o(1/L)$ uniformly in $\alpha$.

For the proof take the upper order
$\langle P_\alpha^0 1,U(z) Q_{\alpha k}^0 1\rangle$ and the reversed lower order, the superscript denoting centring. For $s=|\operatorname{Im} z|/2$ take a heat $s$ on both ends. The normalised first vectors have sum of squared norms at most $e^{C s^{-5}}/L$ by (9). For each $\alpha$ the map on the other side from its orthonormal probability basis to the heated centred columns has operator norm at most $C(1+s^{-1})/\sqrt L$ by the single-row band bound, using real and imaginary parts. This proves the summed bound on the edges up to the heat costs. Use the thin rhombus and suppressor of (12) of the polar history calculation to get (13). Restriction 1 uses the second tail property of (9).

For restriction 2 the other-side maps after scaling by $\sqrt L$ have adjoints tending to zero on each fixed Hilbert vector, uniformly in $\alpha$ at fixed heat. To check this, take a centred version $b$ of any unit second-norm linear combination supported on those outcomes. Its uncentred first norm is at most the square root of their probability. Consequently $\sqrt L\, b$ pairs to zero in the limit against each bounded operator column in a fixed spacelike exterior, uniformly in the choices. Indeed use the spectral projections and commutation to bound each pairing by its probability times the operator norm. The vectors $\sqrt L(1+H)^{-1}b$ are uniformly bounded by the one-row band bound including its high tail. The smooth exterior columns form a graph core by the argument after (16) in the polar history calculation. Thus $\sqrt L T_s b$ is uniformly weakly null. Apply the first tail property of (9) to the normalised first vectors on each edge. On the retained finite-dimensional space the preceding adjoint convergence is uniform, including after the common real translation at that edge point. The tail is small by the full operator bound on the second side. Integrate with the same suppressor, using dominated convergence. This proves restriction 2. The argument allows continuous spectral measurements by refinement.

We will also use the following bound with one more exterior operator $C$ commuting with both groups over a fixed time margin. If $B_i$ are arbitrary Hermitian operations in the second group and $P_i$ a sharp partition in the first, then
$$
   \left|\sum_i\omega(P_i^0 C B_i^0)\right|
        \le \frac{C_*}{L}\|C\|
                         \left(\sum_i p_i\|B_i^0 1\|^2\right)^{1/2}.
                                                                    \tag{14}
$$
Use the upper function with $U(z)C U(z)$ in the middle and reverse below. Apply Cauchy–Schwarz over $i$ with (9) and the single-row bound for each $B_i^0$, then the same rhombus. There is no bound on $\max_i\|B_i\|$ in (13) or (14).

## Removing the size bound from fixed correlations with one unrestricted group

Consider the whole join of a sharp polar group and an unrestricted polar group, still separated by a fixed gap. For centred Hermitian $A$ write $a=A1$. Then
$$
    J\le1,\quad \gamma\to0,\quad d\downarrow0
      \quad\Longrightarrow\quad
           (1+H)^{-1}a\rightharpoonup0 .                        \tag{15}
$$
In particular every fixed positive-time scalar pairing vanishes. There is no bound on $K$ or on the spectral multiplicities. If the columns in question are measured in a common compact probability germ, [positive-heat compactness (16)](YM4_Sharp_Slices.md#compactness-under-the-finite-interval-normalisation) makes the convergence strong. The weak assertion allows the entire second group without a germ hypothesis.

It suffices to consider
$$
                  A=\sum_i P_i B_i
$$
with a sharp partition in group $X$ and arbitrary Hermitian $B_i$ in group $Y$. The general join follows by the normal product representation, Kaplansky approximation and approximation of bounded functions of the abelian factor by finite partitions. Work at each $d$ first, approximating on the vacuum to an error tending to zero and subtracting the scalar mean. A bounded change in the normalisation $J\le1$ has no effect. By (B) and the band sum, $\|a\|^2\le C L$.

Choose a displacement $v_X=C_X d e_X$ large enough for the orthogonality in (AM) of $X$ against this translate. Take $v_Y=C_Y d e_Y$, with $C_Y$ large enough for the analogous $Y$ orthogonality and so that **both** $x=v_Y$ and $x=v_Y+v_X$ separate $Y$ from its translate, with a positive time margin. The radial distance bound along $e_Y$ can lose at most $|v_X|$ in the second case. For small $d$ the mutual separation of the two enlarged groups is preserved. All sharp $X$ projections commute with the translated $X$ projections at equal time, including on spatial overlaps. This uses the common multiplication representation. It follows that $A$ and $A_x$ commute for both choices of $x$. The cone bound and any real 1-Lipschitz clipping $f$ give
$$
     \|(f(A)-f(A_x))1\|\le\|(A-A_x)1\|
                     \le C\|(1-T_d)a\|=o(1).                    \tag{16}
$$
Here $|e^{ip\cdot x}-1|\le C(1-e^{-dE})$ on the joint spectrum. This use of a **spatial** difference avoids any assertion that clipping contracts the time drop of a general quantum operation.

For a given $x$ form the sharp partition $P_\alpha=P_i(P_j)_x$ with $\alpha=(i,j)$. Conditionally on that label use the joint spectral partition of $B_i$ and $(B_j)_x$, which commute. Distinct labels can use incompatible measurements. Apply (13) to these two groups, enlarged by $O(d)$ in their respective polar directions and transverse widths. In the continuous spectral case (13) gives a density in the conditional product space by second-norm duality on simple functions. Use the notation of (13) and put
$$
       \mathcal D=\{d\pi/d\mu<1/2\},\qquad
       r_\alpha=\mu(\mathcal D\mid\alpha).
$$
One has the three bounds
$$
        \sum p_\alpha r_\alpha=O(L^{-2}),\qquad
        \sum p_\alpha r_\alpha^2=o(L^{-2}),\qquad
        \sum p_\alpha\sqrt{r_\alpha}=o(1/L).                   \tag{17}
$$
The first uses (13). For the second split at $r_\alpha>\epsilon$ and use restriction 1 there, then let $\epsilon$ decrease as in the two-history proof. For the third, the set of $\alpha$ with $r_\alpha>L^{-3/2}$ has probability $O(L^{-1/2})$, so its contribution is $o(1/L)$ by Cauchy–Schwarz. For all other indices apply restriction 2 to the bad events themselves, with conditional probabilities at most $L^{-3/2}$. There their total probability is $o(L^{-2})$. Cauchy–Schwarz gives the last estimate.

Take the symmetric clip $f$ at height $k_d L$ with $k_d\to\infty$, $k_d\le L^{1/4}$ sufficiently slow for both little-oh terms of (17) at both displacements, after multiplication by $(k_d L)^2$ and $k_d L$ respectively. Write $C_i=f(B_i)$ and set
$$
          A_X=\sum_i\omega(C_i)P_i,\qquad
          A_Y=\sum_i\omega(P_i) C_i .
$$
We claim that the norms of the spatial differences of both columns at both $x$ tend to zero. Indeed let $Z_\alpha=C_i-(C_j)_x$. By (16) the sum of the squared spectral differences with weights $\pi$ tends to zero. On the complement of $\mathcal D$ the same holds with weights $\mu$, by the factor two bound. For $A_X$ the squared difference is $\sum p_\alpha|\omega(Z_\alpha)|^2$. On the good part use Jensen. The bad contribution before taking the square root costs at most $4(k_dL)^2\sum p_\alpha r_\alpha^2$. For $A_Y$ its difference column is $\sum p_\alpha Z_\alpha1$ by the two marginal identities for $P_i(P_j)_x$. On the good part again use Jensen. The norm on the bad part is at most $2 k_d L\sum p_\alpha\sqrt{r_\alpha}$. Both errors vanish by (17).

By subtraction the $X$ difference also tends to zero at $v_X$, and $Y$ already has this property at $v_Y$. By (AM) each of these two differences has squared $m_d(H)^{1/2}$ norm equal to **twice** the corresponding one-group squared norm with this multiplier. Since $m_d$ is bounded and comparable with $1-e^{-dE}$, we have
$$
                    \delta_d(A_X)+\delta_d(A_Y)\to0.             \tag{18}
$$
In particular both centred columns vanish in inverse graph norm by the one-group proof of (16) of the polar history calculation.

To use (14) apply (13) once more with labels $i$ alone and the spectral resolution of $B_i$. On its good part the product second moment of $f$ costs at most twice $\|a\|^2$, and on the bad part it costs $O(k_d^2)$. Thus $\sum_i\omega(P_i)\|C_i1\|^2\le C L$. For each fixed centred smooth bounded exterior $C$,
$$
             \omega(C f(A))=\omega(C A_X)+\omega(C A_Y)
                                           +O_C(L^{-1/2})
$$
by (14). The first two terms tend to zero by (18). The cost of restoring $A$ is at most $\|C\|\omega(|A-f(A)|)\le C'\|C\|/k_d$ by commutation and $\|a\|^2\le C L$. The inverse graph norms of $a$ are uniformly bounded by (B). Density of the smooth exterior graph core now proves (15). All estimates were applied in the true representation at fixed $d$ before passing to a sequence.

## Two sharp times with the full Hilbert–Schmidt gain

In [the two-time decomposition (7)](YM4_Polar_Histories.md#summing-the-singular-values-and-controlling-rare-outcomes) one may replace the fourth Schatten norm by the Hilbert–Schmidt norm. In particular, for the separate two-time atoms $\alpha$ and $b_\alpha$ their centred columns, in either orientation,
$$
     \sum_\alpha \|T_s b_\alpha\|\le e^{C s^{-5}}/\sqrt L ,
                 \qquad 0<s\le1.                               \tag{19}
$$
This is a variation estimate, uniform even over very small atoms.

We give the details because the two-time histories are not in the measured zero row. Use the same $K_r$ as in (10). For tables of second norm at most one and supremum bounded by any fixed power of $L$, write $b,b'$ for their centred columns. The proof of (6) of the polar history calculation in fact gives
$$
       \|1_{[0,d^{-1/16}]}(H)K_r b\|^2+
       \|1_{[0,d^{-1/16}]}(H)K_r b'\|^2\le C/L .                 \tag{20}
$$
For $d^{1/16}/2\le t\le c r$ repeat its displacement integration using (5) there. The same integration works for every such $t$ since the margins outside the central interval are larger than $\sqrt d$. Every $q_{2^k t}$ on the right is at most $C/L$ by the band bound (4), summing the scalar multiplier and using the total norm for energies above $d^{-1/8}$. Thus each band $[1/t,2/t]$ costs at most $Ct/(rL)$ after the spatial average. Sum and use (4) for the remaining bounded interval. This proves (20).

Average the centred history also in time, starting in $[0,h-d]$, where $h=d^{1/32}$, and multiply by $\sqrt L$. Call the resulting ordinary reading $Y$. It has uniformly bounded second norm. As in (10) of the polar history calculation, overlapping positions cost $C Ld/h$ in the square. At disjoint times use the integral of $\min(1,1/(hE))$ against the two spatially averaged energy measures. The upper tail now costs at most $C Ld^{1/16}/h$ and (20) controls all the rest. For a unit vector $v$,
$$
   \left|\sqrt L\langle v,T_s K_r b\rangle
              -\mathbb E[\overline{V_0 T_s v}\,Y]\right|
                                     \le C\sqrt L h/s .          \tag{21}
$$
This follows by moving just the common start time in the pairing and using $\|H T_s\|\le C/s$.

For $s\ge(\log L)^{-1/5}$ use the same orthogonal approximation, atom cutoff and singular vectors as in (7) of that calculation, now on $T_s K_r b$. The rank is bounded by $L^{C_n}$ and the discarded variation by $L^{-n}$. All right singular vectors with singular value at least $L^{-m_1}$ are bounded by a fixed power of $L$. Apply (21) on these vectors with their left singular vectors, then (9) of that calculation on the common compact window of the spatially translated histories. If there are $q$ retained vectors the result is
$$
       L\sum_{j\le q}\sigma_j^2\le
                    C e^{C s^{-5}}+Cq h/s+Cq L h^2/s^2 .
$$
The two last terms tend to zero even with the full rank in place of $q$. Smaller singular values cost $o(1)$ with $m_1$ large enough. Apply $D_s$ of (12) with the heat divided between the two steps, increasing $n$ for the variation error. Below the resulting threshold in $s$ the plain variation bound (27) suffices, absorbing $\sqrt L$ and any fixed power of $L$ in $\exp(C_n s^{-5})$. This gives the claimed decomposition. For (19) sum the retained norms by Cauchy–Schwarz with weights $p_\alpha$ and use the variation error for the rest.

## An estimate for the initial changes with incompatible operations

With $A=\sum_i P_i B_i$ as in (15), the improved [two-group bound (23)](YM4_Polar_Histories.md#a-sharper-error-for-two-groups) holds unchanged,
$$
       D_A(s,d)\le C\frac d s\,\delta
               +C d\left(\delta\log(2L)+\frac K L\sqrt\delta\right). \tag{22}
$$
Also the loss $\epsilon$ in (1) can be removed for any fixed number of sharp groups and one unrestricted group. Indeed use (19) at each sharp end in the proof of (8), with (9) for a single row. This last argument includes the lossless single-row vector bound in (21) of the polar history calculation.

To prove (22), write $p_{ij}=\omega(P_i T_d P_j)$, $p_i=\omega(P_i)$ and $b_i=B_i1$. After scalar subtraction $\|B_i\|\le K$ by the faithful tensor product. With $\delta_i=\langle b_i,(1-T_d)b_i\rangle$ the product drop is
$$
       \delta_*=\sum_i p_i\delta_i
              +\tfrac12\sum_{ij} p_{ij}\|T_{d/2}(b_i-b_j)\|^2 .
$$
In particular $\sum_{ij}p_{ij}\|b_i-b_j\|^2\le C\delta_*$ by adding the two individual heat losses. For a two-time label $ij$ use the following word at the unrestricted group,
$$
           Z_{ij}(z)=\tfrac12 B_i^2 U(dz)+\tfrac12 U(dz) B_j^2
                                                - B_i U(dz) B_j .
$$
The vacuum scalar of the sum with the corresponding sharp history is the initial drop by the continuation in (8). This remains true for the group motion. For the two square terms sum over the unused time label. The tensor norm cost of each word within its group is at most $2K^2$. Its two vacuum column norms at $z=i$ are at most
$$
              N_{ij}=C K\big(\|b_i-b_j\|+\sqrt{\delta_i}
                                                 +\sqrt{\delta_j}\big).
                                                                    \tag{23}
$$
For the estimate take a single translate $\widetilde B_j$ along the second polar axis by $C_Y d$, commuting with all $B_i$. Then
$$
        \|(B_i-B_j)b_j\|\le K\|b_i-b_j\|
                   +2K\|b_j-\widetilde B_j1\|.
$$
The last difference costs $C\sqrt{\delta_j}$ by the cone bound. Thus $\|(B_i^2-B_j^2)1\|\le 2K\|b_i-b_j\|+C K\sqrt{\delta_j}$. For the square of $B_j$ use (AM) on this same translate. Its drop is bounded by $C\|(B_j^2-\widetilde B_j^2)1\|^2\le C K^2\delta_j$ by commutation. In the first column of $Z_{ij}(i)$ subtract $B_i^21$ from the second square term and use $B_i(b_i-T_d b_j)$ for the remainder. In the adjoint column interchange $i,j$. This proves (23) without assuming commutation of the different choices.

The proof of (5), keeping the two norms at $i$ separately from the bound for the continuation, gives the estimate
$$
       \frac{C(1+s^{-1})}{\sqrt L}
                            (N_{ij}+L^{-n} K^2)
$$
on both centred heated columns, for each fixed $n$. Indeed the extra term in (5) of the polar history proof is exponentially small in $1/\sqrt d$, times $C K^4$ in the square. On the outer edges in (8) use the Hilbert–Schmidt version of (19) on the sharp end and these bounds on the unrestricted end. Cauchy–Schwarz over $ij$, with $\sum p_{ij} N_{ij}^2\le C K^2\delta_*$, gives the separate-disc bound
$$
                 |F(u)-\delta_*|
                 \le C\big(K\sqrt{\delta_*}/L+L^{-6} K^2\big)
$$
on the scalar initial change, using $n$ sufficiently large. The variation error, small heats and tip portions are handled as in (12) of the polar history calculation, keeping the polynomial $L^{-6}$ in the error. The joint Chebyshev argument preserves this bound. The vector estimate of (21) there has already been obtained from (19). Reproduction with degree $C(1+\lambda+\log(2L)+K/(L\sqrt\delta))$ proves (22), followed by the same strong approximation if the sharp partition is refined.
