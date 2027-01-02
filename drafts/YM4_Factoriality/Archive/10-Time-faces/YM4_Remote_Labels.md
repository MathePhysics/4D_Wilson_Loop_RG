# A compact face operation controlled by a remote eigenstate

Use the [compact quantum operations on the time face](YM4_Face_Operators.md) with their hypotheses, including the single-cut lifts, the fixed-period transfer estimates and the positive averaged selectors. Write $j_q$ for the isometry on $\mathcal H_q$, $j$ for its physical restriction, and $\mathcal D$ for the reducing sector of the representation $\pi$. A remote label is a contraction $R$ on the opposite time face diagonal in a simultaneous energy and spatial translation basis. It can vary arbitrarily along the sequence. Transposes at that face are taken in the kernel convention, so the corresponding right multipliers commute with the transfer and the spatial translations.

## A packet at large spatial distance

For any fixed compact packet $F$ of the enlarged reflection space, including a finite word of local quantum operations and bounded ordinary readings, displace it a distance $l$ to the right from a spatial reflection plane. In the reflection space of that plane,
$$
             \|[\tau_u F_l]_x-[F_l]_x\|\longrightarrow0
                  \qquad(l\to\infty)                              \tag{1}
$$
for each fixed Euclidean time shift $u$. The Wilson limits precede $l\to\infty$. It suffices throughout to use the compatible mesh. We include the argument for the quantum insertions because positivity of a classical observation law does not apply to a general row operator.

Use the spatial Gram construction of [the translation estimates](YM4_Face_Operators.md#translation-estimates-for-a-quantum-insertion) on this packet. Its norm at every positive displacement is bounded by a fixed constant. In the square of the norm each time layer carrying quantum operations contains two disjoint copies with the same temporal placement. Their tensor product is bounded by the product of their norms. Each ordinary interval with the two reflected readings is bounded by the corresponding supremum product in the even Schatten estimate. The temporal layouts have positive empty margins. In particular the size of the union in the normal spatial direction does not enter this argument.

Here is a detail about the last use of even exponents. At fixed sufficiently large period $S$ each ordinary interval can be padded within its spare time gaps to width $S/p$ for an even integer $p$, since the spacing of these choices on a fixed range tends to zero as $S$ increases. At a fixed cutoff one can allocate a fractional empty power at one end to achieve the exact width. Interpolate its Schatten $p$ norm between the adjacent lattice widths. At each integer endpoint the even reflected power is bounded by the supremum factor to power $p$ times the empty trace at the corresponding period. In excitation units these traces differ from the trace at $S$ by $o(1)$ at fixed $S,p$ by the shorter fixed heat trace and the spectral bound on the derivative. All remaining empty powers have their exact normalised Schatten factors. Thus there is no positivity assertion on the kernel of a fractional step. The fixed-selector interpolation is taken afterwards.

Write $\xi$ for the spatial reflection vector with a fixed initial margin, $H_x$ for the spatial transfer generator and $V_u$ for tangential Euclidean time translations. For arbitrarily large geometric lengths $l$ the norm estimates on differences in the face note give
$$
      \| (V_v-1)^m e^{-lH_x}\xi\|
                 \le \exp(C_F l^4)\,m!\,(C |v|/l)^m
                           \qquad(m|v|\le c l).                  \tag{2}
$$
In detail, use the two packets in the spatial reflected norm at distance $2l$ plus the initial offset. Take the large array cell side and all the isolating, diagonal and final widths in fixed ratios to $l$, the last interpolation widths a sufficiently small fixed fraction of $l$. One can choose the initial displacement on the same grid and remove the fixed offset into the packet radius. The ratios do not depend on $m$. In the last interpolation the moving half is translated through distances of order $l$, so the Cauchy radii in the Gram matrix proof are at least $c l$. Real bounds from the [axial subdivisions on the auxiliary quotients](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3688) cost at most $\exp(C_F l^4)$. Indeed there are boundedly many large cells and one can subdivide empty periods to a fixed unit at a cost in log mass proportional to volume. For an occupied cell the coordinate copies within its final array all have the same temporal layout or its reflected version. The norm argument for the ordinary intervals and the disjoint contraction bound above apply in the common direction. Alternatively retain fixed empty gaps for the trace, bounding the other intervals in vacuum units and using the pressure comparison with a fixed shortest side. The selector cost after shortening has the same volume bound. Each occurrence is differenced independently before taking the roots, preserving $m$ powers of the displacement per original occurrence. For a finite sum use the norm triangle inequality. This proves (2), with no use of a small-energy expansion of a lattice dispersion relation.

In particular on the surviving spatial space, time translations are strongly continuous on this orbit. With $P_0^x$ the zero-energy projection, the function
$$
                    f(u)=(P_0^x\xi,V_u P_0^x\xi)
$$
is entire and $\log^+|f(u)|\le C_F(1+|u|)^4$. Indeed project (2) to zero energy, where the heat is the identity. The spectral theorem applied to the difference quotients bounds each derivative norm by the right side with $|v|^m$ removed. Sum the exponential-moment series at a sufficiently small fraction of $l$, and take the next geometric $l$ for any prescribed radius.

For real $u$ larger than the temporal diameter plus a fixed margin, $(\xi,e^{-2lH_x}V_u\xi)$ can instead be computed by the time reflection with a free time gap. It extends to that right half-plane with uniformly bounded modulus, independently of $l$: the changing spatial translation is unitary, the two packet norms are fixed, and the gap gives a contraction. The reversed order gives the left half-plane. The real limit as $l\to\infty$ is $f$. Normal families and uniqueness therefore bound $f$ on both half-planes. It is bounded also on the intervening strip $|\operatorname{Re}u|\le b$. For example multiply by $\exp(-\epsilon\cos(\pi u/(4b)))$ and apply the maximum principle on growing rectangles. The real part of the cosine grows exponentially in the imaginary direction, dominating the polynomial bound on the logarithm. Let $\epsilon$ decrease to zero. Liouville's theorem now makes $f$ constant. Hence $V_u P_0^x\xi=P_0^x\xi$, giving (1) by the strong large-time limit of the spatial heat.

## Moving the remote label

Put $R_q=j_q^*Rj_q$. For an upper packet $P$ with a positive margin inside an interval of length $b$ let $C_b(P)$ be the interval operator adjoining $P$ and shifting the input through $b$. It is bounded by the interval-power argument for compact packets. Then
$$
       R_q C_b(P)=C_b(P)R_q,\quad [R_q,T_t^q]=0,\quad
       j_q^* Q R j_q=B_Q R_q=R_q B_Q                             \tag{3}
$$
for every compact near-face operation $Q$. Also $R_q$ commutes with spatial translations.

Here is the time-shift justification. In a pairing with upper and lower packets, move the near time cut through an empty interval or across the entire packet $P$. In the time transfer the corresponding power removed at the remote end can be put on its other side since $R$ commutes with the transfer. Equivalently use the cyclic trace with $R$ antipodal to the moving cut. No inverse power is required. Shift the two selector packets back by time averaging at fixed displacement. The error is bounded by the two boundary norms against the contraction $R$, with the norm on the changed side tending to zero by the selector averages at fixed bounds. This gives the first two identities in (3), using reflected adjoints for the other ordering. For the third, move the cut a small positive $t$ into an empty margin of the lower packet. The upper side now has the column $T_t^q B_Q[G]$ and the lower side $[F_{-t}]$ with $T_t^q[F_{-t}]=[F]$, where $F_{-t}$ is the lower test function packet shifted towards the cut in upper notation. Move the heat back by the second identity. The other order follows by adjoints. Spatial shifts work by the simultaneous diagonal choice and the same selector averaging.

We claim that the compression $R_{\mathcal D}$ to $\mathcal D$ commutes with $\pi(A)$ for every physical bounded local operator $A$. The extra step here is important since compression of $R$ to the physical space alone says nothing about a joint product.

Use a plane with $A$ strictly in the left wedge and the compression $A_q$ of a left lift to $\mathcal H_q$. Write $w=R_q1$, invariant under translations by (3). We show $A_q w=R_q A1$. Take a fixed bounded upper left packet $G$ and approximate $w$ by an upper packet $F$ translated to the right by $l$. More precisely use the mean over $l$ on an increasing arithmetic progression going to infinity, with limiting projection $P_x$ onto the fixed vectors of that displacement. We may approximate $w$ as closely as desired by $P_x[F]$. The single-cut functional (with external reading $G$ and empty input) and (1) give
$$
    \langle G,A_q[F_l]\rangle
           = \langle[\Theta\tau_{-t}F_l\cdot G],A1\rangle+o(1)   \tag{4}
$$
for any fixed $t$ large enough to put the reflected packet after $G$. The external reading may be a compact mixed word. Its two-cut norm bound uses its two disjoint spatial copies as above.

Enclose $F$ strictly in $[0,a]$, put $F^\sharp=\Theta\tau_{-a}F$ and choose $t=a+b$ with $G$ strictly inside $[0,b]$. Then the first vector on the right in (4) is $C_b(G)[F_l^\sharp]$. In the spatial mean
$$
                       \|P_x[F^\sharp]\|=\|P_x[F]\|.            \tag{5}
$$
Indeed the two autocorrelations at spatial separation $l$ differ, up to reversal of the spatial displacement, by a fixed relative time displacement of one entire packet by $2a$. Apply (1) across a spatial plane separating the two packets, and average. The two orientations of the arithmetic progression give the same projection. This also holds for finite sums, since the same $a$ can be used throughout.

Approximate $A1$ by an upper left packet $P$, using totality from the face note. In the mean of (4) the error is at most $\|C_b(G)\|\|P_x[F]\|\|A1-[P]\|$ by (5). For fixed $P$ the same displacement rule (1), now with no left operator, moves the far packet to positive time after $P$. Thus
$$
       \langle[\Theta\tau_{-t}F_l\cdot G],[P]\rangle
               =\langle G,C_c(P)[F_l]\rangle+o(1),
$$
where $c$ encloses $P$. The time shift used in this step is fixed while $l$ goes to infinity. First choose $P$ accurate, then $F$ approximating $w$ as accurately as needed for that fixed $C_c(P)$. Equation (5) bounds the previous error independently of the supremum or the width of this $F$. The limiting expression is therefore $\langle G,R_q A1\rangle$, since $C_c(P)w=R_q[P]$ by (3). This proves the claim on the vacuum.

Compress to $\mathcal D$ and apply the vacuum identity to $A,C,AC$ for local $A,C$. Multiplicativity of $\pi$ gives commutation on $C1$, hence on all physical vectors by cyclicity. By (3) the compressed remote operator commutes with each compact face operation and all its real time translations. Products of distant such operations applied to physical vectors are total in $\mathcal D$ by the face argument. This proves $[R_{\mathcal D},\pi(A)]=0$.

Consequently if $Q$ is any compact quantum operation on the separated exterior parts of [the joint quantum construction](YM4_Face_Operators.md#a-single-joint-quantum-operation-across-a-positive-spatial-gap), then
$$
                         [A,j^* Q R j]=0.                       \tag{6}
$$
Indeed $B_Q$ reduces $\mathcal D$, and $\pi(A)$ reduces the physical sector. Apply (3) before the last compression. The remote label in (6) is arbitrary **diagonal**. No simplicity of the enlarged vacuum space was used.

## Summable approximation on the compact face

Here is the additional uniformity needed for a different operation at every remote label. We work first at a fixed large spatial period $S$ in the full transfer extraction, with its simultaneous energy and momentum basis $e_i$, in excitation units. Denote the fixed-period heat by $T_S$. At each $S$ all the bounded matrices supported on a fixed compact set $E$ on the near face are available as bounded cutoff families. Write $\mathfrak Q_S$ for the norm ultraproduct of these compact matrix algebras and $Q_S$ for the compression of $Q\in\mathfrak Q_S$ to the full fixed-period transfer. No physical subspace is imposed at this step.

For a fixed bounded compact upper packet $G$ with a positive initial margin, write $Y_S(G)$ for its selected upper boundary matrix, including the selector, normalised so that $\|Y_S(1)\|_2=1$. Positive end gaps give these matrices in Hilbert–Schmidt norm after the cutoff limit. In fact truncate the energies at both ends, use the matrix extraction there and remove the truncations by the shorter free traces and the fixed packet bounds. This applies also to mixed packets with the stated temporal margins. For $s>0$ define the linear map
$$
              L_{S,s,G}(Q)=T_S(s) Q_S Y_S(G) T_S(-s).           \tag{7}
$$
The inverse notation removes $s$ from the long empty remote gap. Place the selectors sufficiently far at fixed stage and then take sufficiently large $S$. Equivalently the kernel has $Q$ at time $s$ and all original upper insertions shifted forward by $s$.

For fixed $E,s$ there are finite rank maps $P_{S,J}$ on $\mathfrak Q_S$, **independent of $G$**, of rank at most $J^2$ and norm at most $2J^2$ such that
$$
    \|L_{S,s,G}(1-P_{S,J})\|_{\mathrm{op}\to 2}
               \le C_{S,s,G,p} J^{-p}\qquad(p>0).                \tag{8}
$$
Here and for the bound on $L$ itself the constants for a fixed packet have bounded ordered upper limits. For the vacuum packet the constants can be taken with a common ordered upper bound for $s\ge1$, taking each $s$ fixed through the period and selection limits.

To prove this enclose the insertion at $s$ alone in a time cell of width $w$ with both end margins comparable to $w$, where $w$ is smaller than $s$ and the initial margin of $G$. Use a common initial margin if several packets are used. In the Hilbert–Schmidt product use time Hölder and shortening for this cell. Keep all the remaining bounded packets in fixed separate windows and use the [selector interpolation](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#the-marked-observable-in-one-common-blocking-history) on the remaining length. As in [the interval estimate](YM4_Face_Operators.md#a-displaced-array), the resulting factor for $Q$ is the root of a fixed comparison cube array. For $G=1$ and $s\ge1$ keep **one** fixed $w<1/2$ and add only empty length. Its normalised Hölder factor is one. The selector ratio tends to one separately for every fixed displacement.

One can take $w$ as small as needed in the following estimate. Let $\widehat Q$ denote the compression of the same cutoff matrix on the fixed comparison spatial torus. With $\widehat T$ its excitation heat and $c>0$ fixed and small compared with $w$, the root is bounded by
$$
                      C_w\|Q\|^{1-\alpha}
                         \|\widehat T(c)\widehat Q\widehat T(c)\|_2^\alpha
                                                                    \tag{9}
$$
for some fixed $\alpha>0$. In fact use the three relative time offsets in [the proof of (5)–(6) for the spatial array](YM4_Face_Operators.md#restoring-zero-displacement). On the separated offsets each occurrence costs the displayed Hilbert–Schmidt norm by reserving the two powers $c$ inside its neighbouring gaps. Adjoints and spatial reflections have the same norm. On the whole complex coordinate disc it costs the common operator bound before compression, by (357) in the perpendicular direction. The elementary polynomial extrapolation (6) of that argument gives a positive power of the smaller bound on returning each offset to zero: choose the degree proportional to the logarithm of the ratio of the bounds, using the trivial estimate when that ratio is bounded. The geometric widths can be chosen so that the remainder base in (6) is strictly below one. All the copies contribute before taking the array root. This proves (9) after normalising $Q$ and then by homogeneity. The same proof applies to a non-Hermitian $Q$ with the adjoint reflected copies.

In the comparison space let $P_{S,J}$ lift the map to the first $J$ by $J$ matrix entries of $\widehat Q$, preserving those entries. Use a unit basis with dual coordinate norms one in the finite-dimensional quotient and lift the basis elements with norm at most two. Such a basis follows by maximising the determinant on the product of unit balls. In particular the lift is a sum of at most $J^2$ bounded scalar functionals of norm at most one times matrix families of norm at most two. The heat above the first $J$ energies has Hilbert–Schmidt norm $O_p(J^{-p})$ for every $p$, by the fixed comparison trace at all shorter positive times. These bounds are uniform over further extractions by the same pressure comparisons. The matrix of $Q-P_{S,J}Q$ vanishes on the retained square. Estimate its heat sandwich by the two tails and $(1+2J^2)\|Q\|$. This proves (8). Applying the lift to the adjoint and averaging if necessary makes the map adjoint preserving with at most twice the rank. For (8) with the stated rank one may simply use the complex lift and take Hermitian parts on a self-adjoint input later.

## An independently chosen operation at every label

Let $Q_i$ be any contractions in $\mathfrak Q_S$ and allow them to depend arbitrarily on $i$ and all the limiting indices. The essential consequence of (8) is
$$
  \left(\sum_i
     \|L_{S,s,G}((1-P_{S,J})Q_i)e_i\|^2\right)^{1/2}
                           \le C'_{S,s,G,p}J^{-p}.               \tag{10}
$$
For a map $L$ of rank $m$ into Hilbert–Schmidt space, use an orthonormal basis $D_1,\ldots,D_m$ of its range. The sum of squared entries on the left for $L$ alone is bounded by
$$
                 \|L\|^2\sum_{k\le m}\sum_i\|D_k e_i\|^2
                        =m\|L\|^2 .
$$
Apply this to $L_{S,s,G}(P_{S,2J}-P_{S,J})$ and to successive dyadic differences, using (8) with a larger exponent. Sum in the column square norm. Pointwise convergence at each $i$ identifies the limit and proves (10). The same proof starting with $P_{S,1}$ gives a bounded sum for $L_{S,s,G}$ itself. This calculation does not sum a uniform scalar error over the remote basis.

For example, for $G=1$, let $\epsilon_i$ be the energy of $e_i$. For every $\delta>0$ it follows that
$$
 \lim_{\rm ordered}\sum_i
      \|\mathbf1_{\{H_S<\epsilon_i-\delta\}}
                         (Q_i)_S Y_S(1)e_i\|^2=0 .               \tag{11}
$$
Indeed each such component is amplified by at least $e^{s\delta}$ in (7). The upper limit for the sum before that amplification is thus at most $C e^{-2s\delta}$ for every fixed $s\ge1$. Send $s$ to infinity **after** the ordered limits. The selector remains the original bounded spacetime packet at each stage. This argument does not require that packet to be a bounded sum of products of row measurements.

## Commutation for the controlled operation

Return to the compact exterior set $E$ of (6) and let
$$
           Z=\sum_i Q_i\otimes |e_i\rangle\langle e_i|
$$
act on the two time faces at each approximation, in the remote basis convention above. For arbitrary choices of the $Q_i$ in its unit ball we have
$$
                            [A,j^* Z j]=0.                       \tag{12}
$$
This assertion involves the common limits of the controlled operators. To see why the fixed-period notation suffices, truncate the remote basis first at a finite energy at **fixed** $S$. The two boundary matrices have Hilbert–Schmidt tails tending to zero because of the empty end margins. Thus the error in the pairing against any controlled contraction tends to zero uniformly in the choices. For each retained index use the fixed-period compression on the near side by the same end-margin argument. Exhaust the remote basis at fixed $S$. The fixed-period formulas therefore compute the cutoff limits, including when the table varies with the cutoff.

Replace $Q_i$ by $P_{S,J}Q_i$ and denote the resulting operation by $Z_J$. It is a sum of at most $J^2$ products from (6), each with uniformly bounded factors. The approximation to the compression on $\mathcal H_q$ satisfies
$$
          \|T^q_s j_q^*(Z-Z_J)j_q T^q_s\|\le C_{s,p} J^{-p}
                                \qquad (p>0).                    \tag{13}
$$
We give the operator-norm argument, since a bound on fixed packets with constants depending on their presentation would not suffice. For bounded compact upper packets $F,G$ with positive margins, the two matrices in the pairing at the shifted times are $Y_S(\tau_s F),Y_S(\tau_s G)$. Shift the **selectors** too, at vanishing Hilbert–Schmidt cost in the ordered limits at fixed $J$. On a column of index $i$ the first shifted matrix is now $T_S(s)Y_S(F)e_i\,e^{s\epsilon_i}$. Move these factors onto the other side. The resulting column on the second side is
$$
                     L_{S,s,\tau_s G}((1-P_{S,J})Q_i)e_i
$$
with the same convention of translating the selectors together. In particular there is no unbounded operation on a cutoff approximation error. The two shifted matrices used in the pairing are exact time translations of the packet and its selectors. The first column family without its shift costs $\|F\|$ in limiting Hilbert–Schmidt norm.

For clarity, the maps with argument $\tau_s G$ have the following sharper bound after the ordered limits for each fixed $J$:
$$
   \limsup_{\rm ordered}\|L_{S,s,\tau_s G}(1-P_{S,J})\|_{\mathrm{op}\to 2}
                    \le C_{s,p} J^{-p}\|G\| .                   \tag{14}
$$
Use one cell width $w$ strictly below $s$, independent of $G$. Select a family of nearly norming inputs at each stage. At fixed $J$ these and the residuals are uniformly bounded. The limiting norm on the left is that of $T_s^q B_{(1-P_{S,J})Q} T_s^q [G]$, by the positive interval interpretation and the selector shift. Bound the operator norm by the cell of the single insertion, using the [interval powers on the enlarged space](YM4_Face_Operators.md#a-displaced-array). Equation (9) and the vanishing of its first $J$ by $J$ block give (14). This use of the norming inputs can equally be made on any further extraction realising an upper bound. The comparison heat tails are uniform. For the dyadic sum proving (10), first retain finitely many differences and use (14). The remaining tail vanishes uniformly in ordered upper limit by the original (8) for this fixed packet $G$. Thus the sum in (10) costs $C_{s,p}J^{-p}\|G\|$ in the limit, proving (13) on the dense set and then on the whole space.

The physical compressions of $Z_J$ commute with $A$ even after sufficiently small real time translations. Indeed they are sums of compressions of products $B_Q R_q$ by (3), and the remote factors commute with time translations and with $\pi(A)$ on $\mathcal D$. The compact exterior operations have a common open time interval of commutation by the [joint operation theorem (2)](YM4_Face_Operators.md#a-single-joint-quantum-operation-across-a-positive-spatial-gap). This interval is independent of $J$.

Take real and imaginary parts. Apply [the real time averaging and resolvent proof](YM4_Face_Operators.md#removing-the-two-heats) to the physical compression of (13), using a fixed time support in this interval. The approximants have norms at most $2J^2$, and (13) is available with arbitrarily large fixed $p$ at the chosen $s$. More precisely use $k=\lceil 6\log J\rceil$ in that proof. The upper block costs $2J^2 2^{-k}$ and the lower block $C_{s,p}e^{s(2E_0+2k/a)}J^{-p}$ on input energies through $E_0$, with $a$ the time support. Choose $p>12s/a+1$. The maps $P_{S,J}$ are fixed by the comparison cell before this choice of exponent. Strong resolvent convergence proves (12).

## A single selected face

In particular the exterior restriction of [the simultaneous lift (8)](YM4_Face_Operators.md#microscopic-representatives-with-both-restrictions) can be imposed on the [one-face selection (U)–(V)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#selection-and-a-single-spatial-face). Use that selection with the joint momentum and energy basis. At fixed period write $q_i=\|Y_S(1)e_i\|^2$ for the sampling weights, and $F_i=Y_S(F)e_i/\sqrt{q_i}$ when $q_i>0$. For any physical $F,G$,
$$
  \lim_{\rm ordered}\sum_{i:q_i>0} q_i
    \sup_{\|Q\|\le1}
       |\langle F_i,Q(AG)_i\rangle-
                    \langle(A^*F)_i,Q G_i\rangle|=0 .             \tag{15}
$$
The supremum is over the compact exterior link algebra, with its fixed-period compression understood. Choose independent near-maximisers and phases on the separate labels and apply (12). In using (15) for general physical columns take bounded compact upper approximations in the two-face norm first. The sum of absolute errors is bounded by Cauchy–Schwarz in the remote basis. Equivalently choose their representatives by diagonal approximation together with (U)–(V). Zero-weight labels may be assigned zero controls.

For each finite family of requirements (15) the mean errors tend to zero. Include the Gram and translation requirements of (U)–(V), and choose a common label by averaging and diagonalisation. Interior indicator identities on this face hold in the same choice: the mean of the squared column errors is bounded by the squared error of the two-face action of that indicator. Use countable dense physical columns and fixed finite interior partitions with continuity endpoints. On the resulting single near face the compression of the algebra of exterior link operations controlled by the interior labels commutes with $A$. Indeed, take a finite sum on the interior labels as in the two-face proof. The same reducing-lift argument now gives a bounded representative of $A$ and its adjoint on the **near face alone**, acting trivially on the indicated exterior link factors and preserving each prescribed interior block. There are spare unobserved links on the near face to give the standard representations in that proof. Cutoff representatives for the chosen transfer eigenvectors and matrix elements use the same fixed-period extraction, selecting the cutoff last on each diagonal of finite requirements. The generator is the original transfer with the single eigenvalue normalisation of (V).

The result is for fixed separated exterior layouts, or growing finite requirements in the diagonal order. The interior blocks are the actual prescribed measurements. No assertion about all microscopic operations in the smaller ball follows from the block identities. The argument does not supply a rate for shrinking the exterior gaps as a function of the Wilson mesh.

## Removing the diagonal restriction

In fact (12) holds for **every** contraction $Z$ on the tensor product of the compact exterior link factors and the whole remote face. The proof uses both signs of the remote energy difference. We give it separately, since choosing a single remote eigenvector would not by itself give the assertion on entangled operations.

### One bounded remote factor

First let $R$ be any remote contraction, without stationarity. We show that (3) continues to hold and that $R_q1$ is translation invariant. All estimates below concern compact packet matrix elements, optionally with one compact near-face contraction $Q$. Cut off the remote energies first at fixed period. One may use the compressed remote matrix in the full fixed-period energy space, with transpose chosen so that the entry $R_{ji}$ multiplies the pairing between the $j$th column on the left and the $i$th on the right. Denote $\omega_{ji}=\epsilon_i-\epsilon_j$.

Take an even real smooth compactly supported function $\chi$ equal to one on $[-1,1]$ and put $R^{(\delta)}_{ji}=\chi(\omega_{ji}/\delta)R_{ji}$. This is uniformly bounded by Fourier integration of the real-time conjugations. In the ordered limit
$$
                     j_q^* Q(R-R^{(\delta)})j_q=0               \tag{16}
$$
for every fixed $\delta>0$, also for $Q=1$. For the positive part of $1-\chi(\omega/\delta)$ increase the remote empty length of the left matrix by $l$ and decrease that of the right matrix by $l$. This supplies $e^{l\omega_{ji}}$ in the pairing. On the remote matrix use instead the multiplier
$$
               (1-\chi(\omega/\delta))\,1_{\omega>0} e^{-l\omega}.
$$
Its Schur norm is bounded by the first norm of its inverse Fourier transform, at most $C_\delta (1+l)^2e^{-l\delta}$ for $l\ge1$ by the integrals of the function and its second derivative. Reverse the two lengths on the negative part. The two sharp sign projections are never used as operator multipliers by themselves.

For the changed matrices use Schatten exponents $S/(S/2+l)$ and $S/(S/2-l)$ in trace Hölder. Their product of norms in the selected normalisation is bounded in ordered upper limit independently of each fixed $l$. To check this, reserve the same fixed initial windows for the compact packets as above. On a selector interval with initial length $S/2$ the two changes of the ends are removal of a fixed near length and addition or removal of $l$ at the far end. Interpolate simultaneously on the straight line in these two changes, the reciprocal Schatten exponent being the resulting length divided by $S$. Imaginary powers at the two ends are contractions. Extend the line by a factor tending to infinity in the selector separation, using at most half the near empty margin and keeping the far change fixed before the period limit at each selector stage. At that endpoint a window of width $S/(2L)$ containing the selector and the spare empty powers give the usual selector supremum bound. Its interpolation weight tends to zero. At the starting end the norm is the original normalising factor. The near windows have their fixed bounds, giving the assertion. All changes use positive leftover gaps for large periods. Equivalently use finite energy truncations in the interpolations and remove them first. Sending $l$ to infinity proves (16).

Commuting $R^{(\delta)}$ through a **fixed** extra empty length $t$ by conjugation changes it in norm by at most $C_t\delta$ for $0<\delta\le1$. The multiplier of the difference is $(e^{\pm t\omega}-1)\chi(\omega/\delta)$, whose rescaled inverse Fourier first norm has this bound. The same argument applies to bounded real time shifts. Use (16) on both sides of the cut movements proving (3), and then send $\delta$ to zero. Thus $R_q$ commutes with the heat, the compact interval operators and all $B_Q$, and (3) holds.

We only need spatial invariance of $R_q1$, not of the entire family before compression. It follows from invariance under the heat. In the proof of (1) interchange the roles of time and one spatial coordinate. In the time reflection space the zero-energy projection has trivial spatial translations: the exponential-moment argument (2) now uses two well-separated temporal copies with a common spatial displacement, while the bounds on the two outer half-planes use the spatial transfer with an isometric tangential translation. The same compact mixed words are allowed, with coincident spatially reflected quantum operations on disjoint factors. The argument on the dense packet vectors proves the assertion on the entire zero-energy space. Apply it in the three directions. Consequently (4)–(6) hold for an arbitrary bounded remote factor.

### A general matrix of near operations

For $Z$ write $Q_{ji}$ for its remote matrix of compact face entries in the same convention. At fixed period all finite sections are contractions in the matrix norm of $\mathfrak Q_S$. Indeed this is true on the actual faces before compression, with row and column indices taken from the same orthonormal remote basis. One uses the original block matrix here, **without partial transposition of its near entries**. Finite remote truncations can be removed on the quantities below by the Hilbert–Schmidt tails of the outside packets. We take the adjoint-preserving version of $P_{S,J}$ in (8).

For a linear map $L$ of rank $m$ from $\mathfrak Q_S$ to the Hilbert–Schmidt class and any finite block matrix $C=(C_{ji})$,
$$
         \left(\sum_j\left\|\sum_i L(C_{ji})e_i\right\|^2\right)^{1/2}
                         \le m\,\|L\|_{\mathrm{op}\to 2}\|C\|.   \tag{17}
$$
Indeed expand $L=\sum_{k=1}^m D_k\ell_k$ in an orthonormal basis of its range. The scalar matrix $(\ell_k(C_{ji}))_{ji}$ has norm at most $\|\ell_k\|\|C\|$, by pairing with scalar unit vectors on its two sides before applying the functional. Its transpose has the same norm. The $k$th contribution is the Hilbert–Schmidt product of $D_k$ with that transpose. Sum in $k$. Thus the cost of a rank-$m$ difference is $m$ instead of $\sqrt m$ as in (10), still summable by (8).

Define $Z_J$ by applying $P_{S,J}$ entrywise. Its lift is a sum of at most $2J^2$ products of a compact near matrix with a bounded remote scalar matrix, with total product norm at most $C J^2$. This follows by slicing with the same scalar functionals as in (8), using (17)'s scalar matrix bound. A bounded matrix on the extracted fixed-period basis is represented on the cutoff bases by increasing finite sections. Only its entries on fixed finite levels are required at that stage.

To prove (13) for $Z-Z_J$, use a smooth real partition $b_++b_-=1$ with $b_+$ zero below $-1$ and one above $1$, and $b_-(\omega)=b_+(-\omega)$. On the positive part use the same outward shift of the first packet as in (13). This time moving the two powers supplies $e^{s\omega_{ji}}$ rather than one. Accordingly the entries supplied to $L_{S,s,\tau_s G}(1-P_{S,J})$ in (17) are
$$
                         C_{ji}= e^{-s\omega_{ji}} b_+(\omega_{ji})Q_{ji}.
$$
This matrix has norm at most $C_s$ by the Fourier first-norm estimate, also for the operator entries. On the negative part exchange $F,G$ and use $Z^*$. The adjoint-preserving choice gives exactly the adjoint residual. Equations (8), (14) and the dyadic argument with (17) now give (13) with any fixed power $p$. As before one may first use finite remote rectangles and a finite number of dyadic differences. The summable bounds are uniform in the rectangles. The unshifted pairing is recovered on removing the remote truncations, so this calculation does not apply an unbounded inverse to a limiting error.

Each product in $Z_J$ now uses (6) for an arbitrary remote contraction. The strong resolvent argument after (14) proves (12) with no restriction on the remote matrix. By taking phases at the cutoff this also gives uniformity in the joint contraction in every fixed matrix element.

### Consequence before choosing a remote vector

In the [simultaneous lift (8)](YM4_Face_Operators.md#microscopic-representatives-with-both-restrictions) one can therefore replace the exterior tensor factor by **its tensor product with the entire remote face**. The interior partition remains on the near row. Its projections reduce the physical subspace, so the argument on each label block is unchanged. The resulting representative has the form
$$
           A_n^{\rm near}\otimes 1_{\rm remote},
   \qquad A_n^{\rm near}\in
               \mathcal B(E_n)'\cap\{P_{\lambda,n}\}_\lambda' .   \tag{18}
$$
Here $\mathcal B(E_n)$ denotes all operators on the exterior link factors. Both actions in (8) hold on the original selected two-face isometry, before any choice of eigenvector. The complementary spaces on the near row contain spare link factors and the same standard form proof applies. The representative can also be taken through the one-face column choice by including its squared errors in the averaging. This removes the dependence of the representative on the remote degrees of freedom, with the same restrictions on the interior labels and the exterior geometry as before.

## Noncommuting interior measurements

One may additionally prescribe a unital finite-dimensional algebra $\mathcal F\subset M_{R-d}$ of physical interior operations. Its matrix units have simultaneous gauge-invariant lifts on the near row. The lift of $A\in M_{R+d}\cap M_{R-d}'$ can be chosen to commute exactly with this entire lifted algebra at each cutoff, as well as acting identically on the exterior factors of (18). For the interior lifts one may take a larger excluded set $E'_n\supset E_n$ of the same separated kind outside a coordinate cube enclosing the support of $\mathcal F$. In particular its excluded regions may include boxes in the gap between the inner and outer cubes. This is an assertion about lifts of **specified physical matrices**. It is not an assertion that their physical actions determine all matrices on the inner links.

Here is the construction. Write $\mathcal F=\bigoplus_\alpha M_{k_\alpha}$, with diagonal projections $p_{\alpha i}$ and matrix units $e^\alpha_{ij}$. Use (18) for its elements with exterior $E'_n$ and no other constraints. On the remaining near factors take simultaneous orthogonal lifts $P_{\alpha i,n}$ of the diagonals. For instance lift a self-adjoint combination with distinct real values and use disjoint spectral windows, assigning the spare complement to one branch. On each embedded eigenspace the spectral error is bounded by the vector error divided by the distance to the other windows. Average the original self-adjoint lift over the site gauges before taking the windows. Each gauge preserves the link tensor factors and fixes the embedded invariant representatives. The averaging therefore preserves the limiting actions.

The projected spaces can be given infinite multiplicity in every gauge type present in the remaining near factor. At each stage retain finite-dimensional invariant subspaces inside the diagonal branches capturing the components of a growing finite dense set of embedded vectors to vanishing error. This is possible by finite tensor approximation on the near factor in question and then density of the finite-dimensional representations of the compact site gauge group. On the unused complement partition each multiplicity space into the prescribed finite number of infinite parts. Indeed every gauge type present has infinite multiplicity before the finite truncation. A nonzero analytic matrix coefficient vector of that type is provided by the finite tensor Peter–Weyl expansion on links. Multiplying it by powers of a nonconstant gauge-invariant analytic plaquette character gives independent copies: a nontrivial polynomial in that character cannot vanish on an open set, by connectedness and nonconstancy. There are spare plaquettes in the remaining region. All diagonal choices here are along the original ordered filter, with no uniform rate.

If the diagonal projections are prescribed sharp continuity-set labels as in (8) of the face note, one may instead retain them literally, whenever they form this diagonal partition and are nonzero in the physical space. On a set in the filter each has positive Haar measure on the remaining links. The same analytic coefficient argument works on each such set by the zero-set property of nonzero real analytic functions. This yields infinite multiplicities there without changing the labels.

Lift $e^\alpha_{i1}$ by gauge-invariant contractions $C_{i,n}$ and cut them on the two sides by $P_{\alpha i,n}$ and $P_{\alpha1,n}$, respectively. Suppress $\alpha,n$ for a moment. On a finite-dimensional invariant subspace $L$ of $P_1$ take the polar isometry of $C_i|_L$ and extend it to a gauge-intertwining unitary $U_i:P_1\to P_i$ using the infinite multiplicities. On $L$,
$$
                   \|(U_i-C_i)\zeta\|^2
                              \le \|\zeta\|^2-\|C_i\zeta\|^2 .
$$
This follows from $(1-t)^2\le1-t^2$ on the singular values. It holds after tensoring with the identity on the other links and the remote face. Choose $L$ to approximate the embedded vectors in the first branch as above. The right side tends to zero there because the physical matrix unit is isometric on that branch. The inverse actions follow on the other branch by applying the adjoint to the forward approximation. With $U_1=P_1$, the products $U_i U_j^*$ are exact matrix units on the corresponding block, with both required limiting actions.

Finally take the original representative of $A$ from (18) and average its conjugates by a fixed finite unitary group spanning $\mathcal F$ in this representation. Independent scalar signs separate the summands, and the cyclic shift and diagonal roots of unity generate the matrix algebra in each summand. This average commutes exactly with every lifted matrix and retains the exterior restriction. Each summand has the same limiting action on the physical vectors and their adjoints by the inner membership. For projections take the spectral cut at $1/2$ after averaging. The construction works also for a growing sequence of finite requirements when these are nested finite-dimensional algebras, by diagonalisation. No exhaustion of the interior algebra is used.
