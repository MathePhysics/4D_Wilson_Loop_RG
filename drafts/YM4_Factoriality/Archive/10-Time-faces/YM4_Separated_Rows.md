# Joint boundary readings at separated Euclidean times

Work in one selected ergodic Wilson probability. The cutoff, period, selector separation and selector index limits are in the [order of the construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625). Fix a spatial box and a bounded time interval. Read the spatial links of this box at times $t_1<\cdots<t_m$ on the compatible mesh with successive gaps at least $0<s\le1$. Use arbitrary finite measurable partitions on the individual rows. Write $I_k$ for the outcome of the $k$th reading. The partitions can change with the cutoff.

There are probability vectors $r_k$ for which the joint law satisfies
$$
    \mathbb E_\nu D(I_1,\ldots,I_m)
       \le \exp(C s^{-6})\sum_{\mathbf i}D(\mathbf i)
                                      \prod_k r_k(i_k),\qquad D\ge0 .     \tag{1}
$$
The constant depends on the box and time interval. There is no power loss on the right and no dependence on partition size. The reference probabilities need not be the actual marginals. The assertion is for limiting laws on the labels, or at the cutoff with constants having the stated ordered upper bound. It applies to the compact connected simple groups of the construction. Only ordinary bounded functions occur in this inequality.

For example take the same partition $E_i$ on rows at $0,2s$. Then
$$
       \sum_i\sqrt{\mathbb P_\nu(E_i(0),E_i(2s))}
                                      \le \exp(C s^{-6}).               \tag{2}
$$
Indeed use the diagonal in (1) and Cauchy–Schwarz for the two probability vectors. A bound with a fractional power of the product probability on the right of (1) would not imply this uniform sum.

## Retaining the time direction

Use the [selected cell estimate (2)](../../Working/YM4_Sharp_Row.md#control-of-close-pairs) with the entire $D$ in one packet. This bounds its expectation by a constant times the sixteenth root of the reflected array on a fixed large cube. Apply the estimate first to $D/\|D\|_\infty$ and use homogeneity. Keep every occurrence of $D$ intact until the time cut below.

Use the [rescaled transfer rules](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3677). The following version of the geometry of [the joint cuts](YM4_Joint_Observations.md#geometry-of-the-cuts) uses only the three spatial axes $x,y,z$ for reflections after the initial array. In particular all members of a spatial group are still readings on exactly the same time levels.

* Take $q$ twice a power of the blocking ratio times the length unit, large enough that the packet fits within $q/100$ of its centre in every coordinate. Put $W=250q$, $a=100q$, $c=20q$. Choose the initial comparison cell much larger than $W$ and put the packet far from its faces. On each spatial axis cut intervals of width $W$ about the distinct projected centres, with offsets $W/5,2W/5,c$ respectively. Use the Hilbert–Schmidt bounds on **all** occupied intervals, keeping the empty intervals too. Each squared norm doubles the chosen interval by reflection. After the three axes the spatial periods are $2W$ and the spatial centres are the independent signs of $(W/5,2W/5,c)$. There are two groups of times from the initial time reflection, far apart also across the closing seam.
* In direction $x+y$ the projected centres are $\pm W/5,\pm3W/5$ modulo $2W=5a$. Partition into five intervals of width $a$ with occupied offset $c$. In each occupied doubled interval the two first coordinates differ by $c$, with the two signs of $z$ retained. The periods in $(x,y)$ are $(a,a),(2W,-2W)$.
* The $x+z$ period is now $a$. The four projections are distinct and, up to a common shift, are $0,c,2c,3c$ modulo $a=5c$. Partition into five intervals of width $c$ with occupied offset $4q$. Each occupied doubled interval has just two spatial centres. Their $x$ coordinates differ by $4q$ on a circle of period $c$, since the new period is $c(e_x+e_z)$ and the old tangential periods have first coordinate divisible by $a$.

The lattice positions can use a nearest mesh centre with a corresponding enlargement of the packet by one mesh. One may position the centres on the compatible subgrid in advance. All margins are strict. The power accounting is exact. When an interval is doubled the exponent is halved and every occurrence inside gives two copies. The weighted number of occurrences after the initial sixteenth root remains one. The empty factors cost fixed constants.

For the pressure costs below take $\delta=2uL^{-p}$ comparable to $s$ and no larger than any of the time gaps, including those between reflected groups. Decrease it by a fixed factor if necessary. All auxiliary periods used for empty trace bounds have coordinates in $\delta\mathbb Z$, with bounded physical volume. The rescaled empty mass has logarithm bounded above by $C\delta^{-4}(1+|\log\delta|)$ in the cutoff upper limit. Indeed cut in one axial direction at a time into widths $\delta$, using the squared interval norms and removing any closing shift. Each resulting quotient has one period $2\delta$ on the cut axis and the old tangential periods. After four axes the weighted number of final cubes is the original volume divided by $(2\delta)^4$. For the final cubes sum [the pressure comparison for small sides](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1067) with geometric weights up to a fixed large side, then use the fixed pressure comparison. This argument is made at fixed $s$ before taking any smaller gaps. The same upper bound applies to empty transfer traces with prescribed compatible normal period and the corresponding tangential quotient.

## The order of the last two transfers

At a surviving branch, at each time level $k$ there are two spatial readings separated in $x$. For fixed labels $i,j$ they give multiplication by a single nonnegative indicator $M_k(i,j)$ on the time row. The completed branches have a direct temporal period with no shift. Denote the rescaled temporal transfer through distance $t$ by $T^{\rm lat}_t$. For each gap $t_k$ between successive levels in cyclic order use
$$
 \left|\operatorname{Tr}\prod_k M_k T^{\rm lat}_{t_k}\right|
             \le \max(1,\|T^{\rm lat}_\delta\|)^{\sum_k(t_k-\delta)/\delta}
                       \prod_k \operatorname{Tr}(T^{\rm lat}_\delta M_k).
                                                                       \tag{3}
$$
To verify this, in the transfer eigenbasis bound each matrix entry of $M_k$ by the geometric mean of the corresponding diagonal entries. Sum each index using Cauchy–Schwarz on its two adjacent diagonals. The resulting traces have time length $t_k\ge\delta$. Use $T^{\rm lat}_{t_k}\le\|T^{\rm lat}_\delta\|^{(t_k-\delta)/\delta} T^{\rm lat}_\delta$ by positivity. The extra factor is covered by the pressure estimate. Absolute convergence follows from the positive empty traces. For a gauge projection the indicator is compressed to the invariant space and remains positive.

The last trace $\mu_k(i,j)=\operatorname{Tr}(T^{\rm lat}_\delta M_k(i,j))$ is the unnormalised two-label law on the quotient with the **shortened time period**. On this quotient cut in the spatial direction $x$. There are two occupied intervals of width $2q$ with free gaps at least $2q$. The two label readings can therefore be separated with no further squaring. In the [matrix entry expansion](YM4_Joint_Observations.md#fixed-quotients-and-free-margins) let $\alpha_r,\beta_t$ be the eigenvalues of the two free powers. The occupied interval matrices are $A_i,B_j$, with the closing unitary absorbed in the second matrix. Thus
$$
   0\le\mu_k(i,j)\le r(i)\,r'(j),\qquad
   r(i)=\sum_{r,t}\sqrt{\alpha_r\beta_t}|(A_i)_{rt}|,\quad
   r'(j)=\sum_{r,t}\sqrt{\alpha_r\beta_t}|(B_j)_{tr}| .
$$
At each pair of indices the variation summed over the labels is bounded by the norm of the empty occupied interval. In fact use absolute values of the two unit boundary vectors in the nonnegative path integral and sum the partition indicators. The sum over the indices then costs the product of the traces of the two half gaps. The empty occupied norm is bounded by its doubled trace to power $1/2$. All these rescaled masses have the preceding pressure bound, with the time period $\delta$ now tangential. Hence $\sum_i r(i)$ and $\sum_j r'(j)$ are bounded by $\exp(C\delta^{-4}(1+|\log\delta|))$.

Apply these inequalities at every time level in (3) and sum over **all** the labels with their original nonnegative weights. The result factors into one product-measure integral of $D$ for each occurrence. There are $O(1/s)$ time levels, and the number of spatial branches is fixed. Pull each factor back to the original label order and use the sum of the finitely many reference measures per original time, normalised to probability. The weighted copy count gives exactly the first power of the product integral. The total log cost is at most $C s^{-5}(1+|\log s|)$, implying (1). For each finite partition the normalised reference vectors can be taken to limits by compactness. In particular (2) is independent of the choice of these vectors.

## Operators changing the links

The estimate has a version for positive operator measurements. At each designated time row take finitely many positive operators $A_i$ on the Haar Hilbert space of the links in the compact box, with $\sum_i A_i\le1$. Extend by the identity on other tensor factors. One may in particular take gauge-invariant operators. An insertion cuts the row links in the box into incoming and outgoing variables, applies the operator between them, and retains the usual spatial half weights on the two sides. At different times this defines a time-ordered amplitude. For nonnegative weights $D$ the **absolute value** of the selected amplitude with these insertions satisfies (1), with probability vectors depending on the measurements. The individual amplitudes need not be probabilities. The same estimate with $|D|$ holds for complex coefficients.

Here are the details needed beyond the scalar proof.

1. At a fixed cutoff first compress every measurement to a finite rank projection of the box Hilbert space with continuous basis functions. The insertions then have continuous kernels. Increase the rank to the identity only at this fixed cutoff. All the integral expressions at the start converge by strong operator convergence against the time transfers with positive gaps. Every upper bound is independent of rank. If needed the finite rank projections may be taken invariant by using finite representation cutoffs on each link.
2. The selected cell estimate applies to this amplitude. In its proof take the time interval kernel of the whole packet and use trace Hölder on that interval and the two outside intervals. The selector bounds apply to the two outside factors unchanged. The power of the middle Schatten norm is the alternating packet and adjoint trace, and shortening the number of copies uses monotonicity of the Schatten norms. In the spatial reflection steps the kernel is wholly inside each occupied interval with room for the adjacent plaquettes. Thus it is just an integrated insertion on that side of the cut. One can also bound the middle interval operator itself before the trace step by $\sum_{\mathbf i}|D(\mathbf i)|$ times the norm of the empty transfer of its length, by the norm bounds on the operators between the empty powers. At fixed label count any errors in restoring translated selectors vanish before making the label count larger. The [two time faces](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352) have the same spatial half weights, so there is no change of normalisation at an inserted operator.
3. All later spatial cuts avoid the modified links and their incident plaquettes. A spatial mirror gives a relabelled conjugate operator. A time mirror with conjugation gives the adjoint with reversed time order. Thus after expanding the labels at the time cut, each $M_k$ is the product of two positive operators on disjoint patches, compressed to the invariant space as necessary. The proof of (3) uses only positivity as an operator.
4. At the final $x$ cut the bound on variation needs a different proof. With $C_i$ denoting the occupied interval kernels in this direction, for any unit boundary vectors $v,w$,
$$
 \sum_i|\langle v,C_iw\rangle|
   \le \sup_{|\zeta_i|\le1}\left\|\sum_i\zeta_i C_i\right\|_2 .
$$
Here $\|\cdot\|_2$ is the Hilbert–Schmidt norm. Its square is a doubled spatial interval with an insertion on each of two disjoint patches on **one** time row. One is the spatial reflection with complex conjugation of the other. The original row operator $\sum_i\zeta_i A_i$ has norm at most one, by Cauchy–Schwarz applied to the two families of vectors $A_i^{1/2}v',A_i^{1/2}w'$. The tensor product with the reflected copy is still a contraction. In the time direction the resulting trace is bounded by the rescaled empty mass since the time transfer is positive and the period direct. This gives precisely the pressure cost allowed in the variation bound, without assuming entrywise positivity. Absorb the unitary seam in a boundary vector as before.

These steps establish (1) for the operator insertions. In particular they cover noncommuting effects at an individual row. The estimates are on compact portions of the near row only.

## A bound on the selected heat map

Let $\iota$ be the time-boundary isometry into the ultraproduct of [the two-face spaces](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352) with the positive selectors. Restrict it to the physical vacuum sector. Let $X_i$ be the bounded families of the preceding compact row effects acting on the near face. Set $b_i=\iota^* X_i\iota 1$. Then for $0<s\le1$,
$$
                  \sum_i\|T_s b_i\|\le \exp(C s^{-6}).             \tag{4}
$$
Indeed insert $X_i$ at positive mesh time $s$ in the upper time integral defining the boundary vector. The squared boundary norm is the selected amplitude with the two reflected operator insertions at $\pm s$. It is nonnegative. The projection of the boundary vector to the physical space is $T_s b_i$. Pair with a positive-time list, shift the packet back to time zero and shift the reflected list by the same amount, as in [the proof of (M)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1964). For the shift of the averaged selectors use their vanishing change in supremum norm at fixed selector bounds. On the side of $X_i$ use its contraction bound on the face. On the list side the fixed separated interval estimate controls the norm with the changed selector, before taking the selector limits. Thus only the list carries a divided insertion. Apply the diagonal argument of (2) to the two positive effects, and use contractivity of projection. General $s$ follows by taking a compatible positive time between $s/2$ and $s$.

There is a single state $\sigma_s$ on the bounded compact link families for which
$$
        \|T_s\iota^* X\iota 1\|\le \exp(C s^{-6})\sigma_s(X),
                                      \qquad X\ge0.               \tag{5}
$$
In fact for any finite positive family use (4) after division by the norm of its sum. The resulting inequality also holds with arbitrary positive scalar weights. If no state satisfied the finitely many lower bounds on its values, separation from the upward closed orthant of permitted values would yield nonnegative weights contradicting this inequality, since the maximum of a positive element on states is its norm. Compactness of the state space gives (5). This statement does not assert normality of $\sigma_s$ in a particular continuum representation. Nor does it require lifting an arbitrary admissible spherical observation to a compact face.

## A sum with a heat interval between the measurements

Let $B_i,C_j$ be the physical compressions of two finite families of compact row effects as in (4), allowing different boxes. Suppose they commute with $\alpha_t A$ for $|t|\le g$, where $A$ is an arbitrary bounded Hermitian kernel and $\alpha_t$ denotes real time translation. For the spherical input it suffices that the compressions belong to $M_{R-d-g}\vee M_{R+d+g}'$. This uses the two orders of the spherical condition. For example compact patches in separate exterior coordinate half-spaces with strict clearance can be used by [the single-cut compression formula (86)](../../../FACTORIALITY_4D.md#L1798), with its stated reflection hypothesis. One does not have to lift $A$ to any of these faces.

For an arbitrary complex matrix $D$ and $0<h\le \min(g/16,1)$ put
$$
 Y_h=\sum_{ij}D_{ij} B_i T_h C_j,\quad
 m_h=\max(\|Y_h1\|,\|Y_h^*1\|),\qquad K=\max_{ij}|D_{ij}|.
$$
Take a real smooth density $\chi$ supported in $(-g/4,g/4)$ and $A_\chi=\int\chi(t)\alpha_t A\,dt$. Uniformly in the families of effects and in the matrix,
$$
 \left|\sum_{ij}D_{ij}\,\omega(B_i[A_\chi,T_h]C_j)\right|
       =|\omega([A_\chi,Y_h])|
       \le C_g h\,\|\chi'\|_1
               \big(\|A1\|\,m_h + e^{-g/h}\|A\| K\big).          \tag{6}
$$
The constant may depend on the containing compact boxes. The first term uses the two column norms after the sum. In particular for $b/h$ such sums with $\sum_k m_{h,k}^2\le1$ and uniformly bounded $K$, the sum of the absolute values tends to zero for fixed $b,g,A,\chi$.

Use the holomorphic function in $0<\operatorname{Im}z<h$
$$
     F(z)=\sum_{ij}D_{ij}
                 \langle B_i1,e^{izH}A e^{-(h+iz)H}C_j1\rangle .
$$
On $|t|\le g$ the boundary values $F(t)$ and $F(t+ih)$ are respectively $\omega(\alpha_t A\,Y_h)$ and $\omega(Y_h\alpha_t A)$. They are bounded by $M=\|A1\|\,m_h$. On the interior lines (4) applied on each side gives, with $r=\min(\operatorname{Im}z,h-\operatorname{Im}z)$,
$$
                 |F(z)|\le L_0\exp(C r^{-6}),\qquad L_0=K\|A\|.  \tag{7}
$$
This is where the Wilson estimate on the entire sum of the damped column norms is needed. A bound on a single effect would introduce the sizes of the outcome sets.

Here are details of the maximum principle near the four corners, since the logarithmic majorant in (7) is not integrable up to a vertical edge. Use
$$
  w_\pm=\exp(\pi(\pm z-g/2)/h),\qquad
  b(w)=\operatorname{Re}\frac{w^{1/8}}{(1-w^2)^6}.
$$
The arguments of $w_+,w_-$ are respectively in $(0,\pi)$ and $(-\pi,0)$. Restrict both to $|\operatorname{Im}w|<\epsilon(1-|\operatorname{Re}w|)$ with $\epsilon=1/40$. On this region $|\arg(1-w^2)|\le2\epsilon$, so $b(w)\ge c|w|^{1/8}|1-w^2|^{-6}$. On a nonhorizontal side the corresponding $|w|$ is bounded below by a numerical constant, and $|1-w^2|\le C\sin(\pi\operatorname{Im}z/h)\le C' r/h$, by the equality defining the side. Thus
$$
   C_1(h^{-6}+g/h)\{b(w_+)+b(w_-)\}
$$
majorises $\log(|F|/(M+L_0e^{-g/h}))$ on all sides for a sufficiently large $C_1$. Zero functions are omitted. At the four ends the majorant tends to infinity and each fixed finite sum $F$ is bounded up to the real edges by ordinary contractivity. The maximum principle applies by excising small neighbourhoods of the ends and then restoring them. On $|\operatorname{Re}z|\le g/4$ both $|w_\pm|\le e^{-\pi g/(4h)}$, and the resulting majorant is bounded above by $C_g$. This proves
$$
                   |F(z)|\le C'_g(M+L_0e^{-g/h})
$$
throughout that inner rectangle. Integrate $\partial_v F(t+iv)=i\partial_t F(t+iv)$ against $\chi(t)$ between the two edges, integrating by parts in $t$ and using continuity at the endpoints. This proves (6). The proof also allows a compactly supported time weight of bounded variation with total variation replacing $\|\chi'\|_1$.

The heat in (6) acts on the physical space. In particular the product of two compressions with this heat between them cannot automatically be replaced by the compression of a joint function of the two microscopic rows.

## Partitions of entire spacetime packets

One can extend (2) to readings of **all** links of a bounded spacetime packet with positive distance from the reflecting plane. This includes normal links and arbitrary temporal histories. Choose any one of the four coordinate directions as normal. If the distance is at least $s>0$ and $E_i$ is any partition of the packet, then
$$
              \sum_i \|[1_{E_i}]\|_{\rm refl}\le C_s .            \tag{8}
$$
Here $C_s$ can depend on the enclosing box as well as the distance, independently of the partition. The statement holds for the compact-readings reflection space of the selected law. A uniform upper bound also holds for the sums before the ordered limits. The elementary replacement for the diagonal matrix-element inequality in (3) is as follows.

Let $K_w(\xi,\eta)$ be the empty axial transfer through a time interval of width $w$ in the common rescaled units. Split it into nonnegative kernels $K_{ij}$ by the two labels on the two spatial copies in that interval. In particular $\sum_{ij}K_{ij}=K_w$. Close with an empty interval of **the same width**, and set
$$
         \mu(i,j)=\operatorname{Tr}(K_{ij}K_w).
$$
For any two boundary unit vectors $\phi,\psi$,
$$
         \sum_{ij}\frac{|\langle\phi,K_{ij}\psi\rangle|^2}{\mu(i,j)}
              \le 1.                                            \tag{9}
$$
Omit zero masses. In each summand apply Cauchy–Schwarz in the two end rows with weight $K_{ij}(\xi,\eta)K_w(\eta,\xi)$. The second integral has density $|\phi(\xi)|^2|\psi(\eta)|^2 K_{ij}(\xi,\eta)/K_w(\eta,\xi)$. The densities sum to the product of the two squares by symmetry of the empty kernel. The same proof holds for arbitrary partitions with a joint label in place of $(i,j)$.

Apply the spatial geometry above to $D=\sum_i w_i1_{E_i}1_{\Theta E_i}$, $w_i\ge0$, with the pair and its reflection strictly inside the comparison cell. The initial time direction in that geometry is now the chosen normal for (8). In the final quotient there are four temporal groups of packets, two for each occurrence of the reflected pair in the time direction. Separate them by fixed empty gaps, taking an occupied interval strictly around each temporal group. The interval widths and the free gaps are chosen compatible. Each occupied interval has two copies separated in the last spatial coordinate $x$.

Use the free transfer eigenbasis expansion at these gaps. The $\mu$ in (9) is a true two-packet measure on the quotient with direct temporal period $2w$. Its two spatial label sets have the positive $x$ gap used after (3), so the final spatial variation estimate there gives $\mu(i,j)\le r_i r'_j$ with bounded sums of these two measures. It applies to the **whole** occupied interval of each packet, because the final cut is spatial and leaves the normal history intact. After pulling back reflections and taking a sum of the finitely many references, one can use the same probability vector $p_i$ with a constant $C_s$ throughout. Thus each occupied interval matrix entry, regarded as a table $a_{ij}$, satisfies
$$
                 \sum_{ij}\frac{|a_{ij}|^2}{p_i p_j}\le C_s .
$$
Two such tables refer to the same label pair in the two temporal occurrences of an original reflected pair. For the weights $w_i=1/p_i$ their contracted absolute sum is bounded by $C_s$ by Cauchy–Schwarz. The other two tables are treated identically. One may add a probability with strictly positive entries to the reference before normalising. The free eigenvalue sums cost the fixed empty traces. Taking all roots therefore gives $\sum_i\mathbb P_\nu(E_i,\Theta E_i)/p_i\le C_s$. This proves (8) by Cauchy–Schwarz. All the choices of references are made before using the weighted array and depend only on the partitions and geometry. No factor is raised to the number of microscopic times in the packet.

## The estimate on arbitrary incoming vectors

There is a stronger version of (4) for row multiplications. Let $B_i$ be compressions of the indicators of any finite partition of the compact row data, on $\mathcal H_c$ of [the endpoint calculation](YM4_Endpoint_Cancellation.md#the-common-hilbert-space-needed-in-the-middle) or on a common reducing space for the heat and these compressions. Use $T_s$ for the heat there. Then
$$
    \sum_i\|T_s B_i T_s\|\le e^{C s^{-6}},\qquad
    \sum_i\|T_s B_i v\|\le e^{C s^{-6}}\|v\|,
                                    \qquad 0<s\le1 .             \tag{10}
$$
To prove the first assertion choose a time cell of width $w$ comparable to $s$, $w\le s$, with the indicated row in the middle third. Use the [interval-power proof](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1144) and [selector interpolation](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#the-marked-observable-in-one-common-blocking-history) as in [the heat estimate for a square](../02-Reconstruction/YM4_Sharp_Multiplication.md#a-heat-bound-with-two-paths-at-the-same-time). The sandwich norm for label $i$ is bounded by a constant times the reflected root on a fixed ordinary comparison cube, with the **same label** in every copy. Take the spatial cell side one half of that cube's side and large compared to the packet. There are eight spatial copies at each time level, and the time gaps between levels are at least $2w/3$.

Apply the three spatial axial cuts and the two spatial diagonal cuts above, unchanged for this whole string of levels. At each surviving branch there are two spatial copies at each time. The temporal trace bound (3) and the final spatial splitting give a bound $C_s p(i)^2$ per time level for the **two** copies, with $p$ a probability vector. It is common to all labels, by summing the references before normalising. The time levels at this step carry identical spatial readings up to the finitely many reflections, and all shortened time periods can be the same. The free traces and the factor in (3) cost at most $\exp(C s^{-6})$ over all levels. Taking the roots leaves exactly $p(i)$ because each original occurrence contributes one power and the weighted count is one. Sum over the labels. One can take the partition fixed in the interval-power argument, then use the uniform bound for all partition sizes. For the second assertion use
$$
        \|T_s B_i v\|\le\|T_s B_i T_s\|^{1/2}\|B_i^{1/2}v\|
$$
and sum by Cauchy–Schwarz, since $\sum_i B_i=1$.

## A commutator identity with arbitrary columns at both ends

Use partitions $B_i,C_j$ as in (10) and $Y_h=\sum D_{ij} B_i T_h C_j$, $|D_{ij}|\le K$. The form of this operator is
$$
                 \langle f,Y_h v\rangle
                       =\mathbb E_\nu[\overline{f_0}D v_h],       \tag{11}
$$
where $D$ reads the labels at the two endpoints. Indeed for bounded compact upper readings on the two outside intervals condition on the endpoint rows and a common remote row. The two outside readings can be replaced by the respective conditional means, using the original plaquette law. Equivalently insert the indicators on the corresponding faces and use the positive heat shift. The [common remote-face identity](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell) gives the same limiting means. Cauchy–Schwarz extends the identity to arbitrary columns and gives $\|Y_h\|\le K$. It also works on a reducing space.

Suppose $\alpha_t X$ commutes with all $B_i,C_j$ on this space for $|t|\le g$, and $X$ is norm smooth in real time. Write $X^{[j]}=\operatorname{ad}_H^j X$ with $X^{[0]}=X$. Then for every $m\ge1$,
$$
   \boxed{\displaystyle
      \left\|X Y_h-\sum_{j=0}^{m-1}\frac{h^j}{j!}Y_h X^{[j]}\right\|
                          \le C_g K\,\frac{h^m}{m!}\|X^{[m]}\| .}  \tag{12}
$$
The constant for $0<h\le\min(1,g/16)$ is independent of $m$, the coefficient matrix and the initial and final vectors. For a compact time average supported strictly inside the clearance one can just take the $m$th derivative of the weight.

Indeed use the strip in (6) with arbitrary unit vectors in place of both vacua, moving $B_i$ to the first vector and $C_j$ to the last. On the lower and upper edges the operator values are $\alpha_t(X)Y_h$ and $Y_h\alpha_t(X)$, respectively. The $m$th complex derivative is the same sum with $i^m X^{[m]}$ in place of $X$ by norm differentiation in $t$. These derivatives still commute in the open interval, and their horizontal estimates are at most $K\|X^{[m]}\|$ by (11). Equation (10) supplies (7) throughout the strip with $L_0=K\|X^{[m]}\|$. The corner argument bounds the derivative on the imaginary segment by $C_g K\|X^{[m]}\|$. Taylor expansion from $ih$ to zero gives (12), since $(-i)^j i^j=1$.

In particular take $X=X^*$, $a=X1$, and set $v=a$ in (11). Then
$$
   \mathbb E_\nu[\overline{a_0}D a_h]
       =\mathbb E_\nu[D(X^2 1)_h]
          +h\,\mathbb E_\nu[D([H,X]X1)_h]
          +O(C_g h^2 K\|[H,[H,X]]\|\|a\|).                      \tag{13}
$$
The first term contains the row representative of the **operator square**. In general that representative is not the square of the row function. The expansion works for all joint bounded functions of the sharp physical interior and exterior multipliers with real-time clearance, by [their physical identification](../02-Reconstruction/YM4_Sharp_Multiplication.md) and bounded approximation by endpoint partitions. In particular $v$ in (11)–(12) can itself depend on the layer, with no commutation condition on that column.

## What happens to a coefficient on the last row

Let $\mathcal B_h$ be the sigma field of the admitted sharp readings on the two rows, on the two sides jointly. For a smooth unitary $U$ obeying the same commutations let $u=U1$ and $b=U^*Hu$. Then
$$
 \left\|\mathbb E_\nu[\overline{u_0}u_h-1+h b_h\mid\mathcal B_h]\right\|_1
                       \le C_g h^2\|[H,[H,U^*]]\| .              \tag{14}
$$
In fact use (12) with $X=U^*$ between $1$ and $u$. Here $[H,U^*]u=-b$ and $\|b\|=\|Hu\|$. Dualise against the whole unit ball of $\mathcal B_h$. In particular the coefficient at order $h$ has second norm bounded by $\|Hu\|$, independently of the data.

More generally take $X=X^*$ as in (13) and let $v$ be **any** physical column. For every $\mathcal B_h$-measurable $D$ with $|D|\le K$ put $p_h=\mathbb E_\nu[D\mid X_h^{\rm row}]$, where the conditioning is on the **entire** last row. Then
$$
 \begin{split}
 \mathbb E_\nu[(\overline{a_0}-\overline{a_h})D\,v_h]
   &= \mathbb E_\nu[p_h\{(Xv)_h-\overline{a_h}v_h\}]\\
   &\quad + h\,\mathbb E_\nu[p_h([H,X]v)_h]
         +O(C_g h^2K\|[H,[H,X]]\|\|v\|).                         \tag{15}
 \end{split}
$$
Use (11)–(12) with the two columns $1,v$, and take the conditional expectation on the right. This remains valid with only first integrability of the row product, by truncation and the two second norms. In particular the part of a reading with zero last-row prediction costs $O(h^m)$ for every fixed $m$ by (12), even with the unrestricted coefficient $v_h$. For $D$ of vanishing second norm the second term is $o(h)$ uniformly on bounded sets of columns. The first term is exactly where knowledge of the multiplier action is needed. One cannot subtract $p_h$ inside the class of allowed observations without showing that it is still measurable there.

For example let $f$ be a bounded real sharp bulk multiplier and set $D=f_0-f_h$. By reflection and the conditional prediction identity, $p_h$ is the last-row representative of $(T_h-1)f$ (here $f$ in the latter expression denotes its vacuum column). Take real $a$ and a bounded real physical row column $v$. If $f$ is in the generator domain, (15) gives
$$
   \lim_{h\downarrow0}\frac1{2h}
     \mathbb E_\nu[(a_0-a_h)(f_0-f_h)v_h]
       = \tfrac12\,\mathbb E_\nu[(Hf)_0(a_0v_0-(Xv)_0)].         \tag{16}
$$
It suffices that $a_0 v_0$ be in second norm. Without generator regularity the first term of (15) divided by $2h$ uses $(1-T_h)f/h$ and has an $o(1)$ error for a fixed coefficient. The term is zero when $v$ itself is a true multiplier in the commuting bulk. This is a cancellation on the selected Wilson history and does not impose any localisation on $v$ in (15).

## Conditioning in full row norm

For **true sharp multipliers** of [the selected Wilson sector](../02-Reconstruction/YM4_Sharp_Multiplication.md), rather than arbitrary compressions, one can remove the restriction on the last coefficient entirely. Use a bounded joint reading $D$ of these multipliers at $0,h$ and define $P_h(D)v$ by
$$
       j P_h(D)v =\mathbb E_\nu[D v_0\mid X_h^{\rm row}]
$$
with the last row recentered at time zero on the right. Then $P_h(D)v$ exists in the physical sector for every physical $v$. If $X$ has the commutations and time regularity of (12), the following identity has an error in **ordinary probability second norm** for the whole last row:
$$
 \left\|\mathbb E_\nu[D(Xv)_0\mid X_h^{\rm row}]
      -\sum_{k<m}\frac{(-h)^k}{k!}
                       \big(X^{[k]}P_h(D)v\big)_h\right\|_2
           \le C_g\frac{h^m}{m!}\|D\|_\infty\|X^{[m]}\|\|v\|.    \tag{17}
$$
In particular the inequality can be paired against **any** second-norm coefficient of the whole last row, even if its column is outside the physical space.

To check the definition first use $D=f(X_0)c(X_h)$ with $f,c$ true multipliers. Then $f v_0$ is the row representative of the physical column $M_f v$ by (1) of the multiplication result. Its prediction given the whole last row is the representative of $T_h M_f v$. Indeed for bounded restart inputs this is the reversed [conditioning identity (26)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell), followed by the remote-face removal and conditioning on the near row alone. Pass to all physical inputs by contraction. Multiplication by $c$ again preserves the physical space. Thus $P_h(D)=M_c T_h M_f=Y_h(\bar D)^*$. Take bounded rectangular conditional averages to pass to all $D$. For each fixed $v$ convergence after multiplication by $v_0$ follows by clipping $v_0$ first. The physical range is closed. Taking adjoints in (12) for $X^*$ proves (17). For Borel partitions of continuous row variables one can use simple approximations with continuity endpoints and then bounded convergence in probability. The constants in (10) are independent of the partition.

The estimate is unchanged for finite matrices of readings, using the essential supremum of their pointwise matrix norm and the Hilbert sum norm on columns, with $X$ acting diagonally. For (10) on a vector with several components use the very same sandwich norms and $\sum_i B_i=1$. For (11) use Cauchy–Schwarz pointwise on the two vectors of row entries. The strip proof is then identical, with the matrix placed only between the two vector factors. In particular for $D_j$ with $\sum_j|D_j|^2\le1$ one can sum **the squares** of the errors in (17), with a single squared right-hand side using $K=1$.

For instance, put $a=X1$ and $p=P_h(D)1$. If $p=0$ the left conditional mean in (17) on the vacuum is $O_m(h^m)$ for every fixed $m$ for a smooth $X$. For general $D$ the exact leading expression for the difference, acting on this same vacuum, is
$$
      \mathbb E_\nu[D(a_0-a_h)\mid X_h^{\rm row}]
          =(Xp)_h-a_h p_h-h([H,X]p)_h+O_{L^2}(h^2).
$$
Here $p_h$ denotes the representative of $p$ on the last row. The constants are for fixed smooth $X$ and bounded tables. The identity $p\in\mathcal H$ does not imply $(Xp)_h=a_h p_h$. In fact when $D=f(X_0)$, $p=T_h f$, so the prediction has passed through a positive heat even though $f$ itself is a sharp multiplier.

## The conditional squared increment

Take a bounded time-smooth $X$ with the same clearance, possibly non-Hermitian, and $a=X1$. Define the real row functions
$$
       r=|ja|^2-\operatorname{Re}j(X^*X1),\qquad
       e=-\operatorname{Re}j([H,X^*]X1).
$$
Then $\mathbb E e=\|H^{1/2}a\|^2$, $\mathbb E r=0$, and $r$ has zero conditional mean on the admitted readings of **one** row. Indeed for each bounded real function $f$ of them, $M_f$ commutes with $X$ and $X^*$ and acts by multiplication. The expectation of $f|ja|^2$ is $\omega(X^*M_f X)=\omega(M_f X^* X)$.

For the two-row field $\mathcal B_h$ of (14), in first norm one has
$$
 \boxed{\displaystyle
  \mathbb E_\nu[|a_0-a_h|^2\mid\mathcal B_h]
    =\mathbb E_\nu[r_0+r_h+h(e_0+e_h)\mid\mathcal B_h]
              +O_{L^1}(C_g h^2\|X^{[2]}\|\|a\|).}              \tag{18}
$$
Apply (12) with $X^*$ between $1$ and $a$, take real parts against real readings, then reverse the two times. Subtract the sum of these two expansions from the sum of the ordinary row squares. In particular
$$
    \|\mathbb E_\nu[r_0+r_h\mid\mathcal B_h]\|_1
      \le 2h\left(\|H^{1/2}a\|^2+\|e\|_1\right)
                     +O(C_g h^2\|X^{[2]}\|\|a\|).
$$
There is also the identity $\mathbb E_\nu[f e]=\operatorname{Re}\langle f a,Ha\rangle$ for every bounded real one-row reading as above. In fact move $X^*$ through $M_f$ in the second term defining $e$. The real first term is zero by differentiating the real pairing between $X^*X1$ and real-time translates of $f1$ on the clearance interval, placing the derivative on $X^*X1$. This needs no generator regularity of $f1$.

The order $h$ in this estimate is also the order of the full expected squared increment. Consequently division by $h$ cannot discard the conditional $r$ term by the displayed bound. The term is identically zero when $X$ acts by a sharp multiplier. The argument for general $X$ uses no such representation.

## Locality of short-time predictions and their second moments

Use genuine bounded physical row multipliers supported in a common compact spatial box. Suppose their real time translates for $|t|\le g$ belong to a fixed von Neumann algebra $N$. Examples are the [averaged square multipliers](../02-Reconstruction/YM4_Sharp_Multiplication.md) with a strict margin in one double cone, or the two families on opposite sides with a strict margin in their joint algebra. Let $D_h$ be any uniformly bounded joint function of their values at arbitrary times in $[0,h]$ on a finite mesh with minimum gap
$$
                    \sigma_h\ge h\exp(-g/(64h)).
$$
Include both endpoints, adding dummy observations if necessary. Denote the prediction on the entire first row by $p_h=\mathbb E[D_h\mid X_0^{\rm row}]$, and use the ordinary selected row probability. Every weak-star limit of $p_h$ acts by multiplication on the physical sector and its restriction belongs to $N$. The same is true of the limits of $\overline{p_h}q_h$ for another such prediction $q_h$ on the same mesh. The assertion concerns actual limits, allowing extraction, without a rate of convergence in probability.

First extend (12) to these time strings. For the strip argument on a string, the partial products over one side of a gap, with all their labels summed in norm, now cost at most $\exp(C m\sigma_h^{-6})$ on a unit vector, with $m$ the number of times. Indeed use the second estimate in (10) successively starting at the outside vector, reserving at least half the current gap on the side chosen as in [the derivation of (7) for strings](YM4_Endpoint_Cancellation.md#intermediate-observation-times). For fixed labels on that side use (11) on the other side, including its version for the whole intervening history. For bounded products of sharp multipliers the latter follows by successively conditioning at the designated times, using the heat intertwining on physical columns after each multiplication. General bounded joint tables follow by rectangular conditional averages, with uniform norm bound, first at fixed geometry. In the logarithmic majorant of the string argument the new term is at most $C m\sigma_h^{-6}e^{-3g'/(4h)}$, bounded and tending to zero for $g'=g/2$, even on intervals of length $2h$ with the original gap lower bound. Here $m\le 2+2h/\sigma_h$. Apply the same reasoning to each derivative in real time. This gives (12) for the strings with the indicated spare clearance.

For any $X\in N'$ average $X$ over real times with a fixed smooth density supported in $(-g/4,g/4)$ to get $X_\chi$. It commutes over the required interval, since translations can be moved to the observed multipliers. For the physical operator $Y_h$ of the table, (12) implies $\|[X_\chi,Y_h]\|\to0$. The operators $Y_h$ are bounded by $\|D_h\|_\infty$. Hence their weak operator limits commute with $X_\chi$ and, by removing the fixed average afterwards, with $X$. This proves membership in $N$.

For any two physical columns $f,v$ one has
$$
   \langle f,Y_h v\rangle
     =\mathbb E[\overline{f_0}D_h v_h]
     =\mathbb E[\overline{f_0}p_h v_0]+o(1)
$$
by second-norm continuity. There is more than equality after compression. By physical multiplication between all the heat gaps, $j Y_h v$ is the prediction of $D_h v_h$ on the first row. Thus
$$
            \|jY_h v-p_h jv\|_2
               \le\|D_h\|_\infty\,\|v_h-v_0\|_2 .
$$
The physical range is weakly closed, so multiplication by every limit preserves that range. Use conjugate tables for adjoints.

For the product assertion use the stationary selected Markov realisation at each fixed mesh. Reflect the first packet into the past and conjugate it, and keep the second in the future. Conditional on the entire central row the two histories are independent, and the prediction of their product there is $\overline{p_h}q_h$ by reversibility. This is the [selected Markov identity](../07-Grids-and-energy/YM4_Increment_Matrix.md#the-temporal-calculation) on bounded readings. Use bounded approximation at that fixed mesh for the actual sharp variables. In the last displayed proof use the interval $[-h,h]$. In matrix elements both outside vectors can be replaced by their values on the central row with a vanishing error. For the range assertion, pair the conditional prediction of the product times $v_0$ at the central row with a fixed arbitrary row vector. If that row vector has no temporal continuity one must take care. In the present assertion $\overline{p_h}q_h$ is a uniformly bounded product of temporally continuous row vectors at each fixed $h$, hence belongs to the closed continuous subspace. The same applies to its product with $v_0$ by clipping. It suffices to pair against continuous row vectors, for which the change to an outside row costs $o(1)$ by continuity. The outside-row prediction with $v_h$ at the other end belongs to the physical sector. This proves the range assertion also for the product.

In particular, for $X$ commuting with $N$ and $r$ as in (18), both $\mathbb E[r p_h]$ and $\mathbb E[r\,\overline{p_h}q_h]$ tend to zero, uniformly for tables in the unit ball with the stated mesh and compact support. Every cluster multiplier belongs to $N$ and is therefore annihilated by $r$. This step is at order one. It gives no licence to divide that convergence by $h$.
